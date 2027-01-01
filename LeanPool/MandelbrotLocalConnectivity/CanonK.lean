/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CanonJ
public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimA

/-!
# Canonical weighted arc diagrams, part K: assembly of the diagram

`build`: a finite family of inequivalent arcs, and a set `κ` of indices, give a `Surf.Canon` with
its `Canon.Quads`, whose arcs are the arcs of `κ` of width greater than 2.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.CanonProof
open MLC.Funnel MLC.Surf

section defs
variable {U : Set ℂ} {p : ℕ} [NeZero p] {K : ZMod p → Set ℂ} {h : ZMod p → ℝ}
  {P : ZMod p → ℂ → ℂ} {lw : ZMod p → ℝ} {Cerr : ℝ} {D : Canon U K lw Cerr}

/--
**Every listed arc comes from a pair of ideal intervals** `I ≠ J`, with `XH = W(I, J) - 2`; the
isomorphism `E.M'` of the universal coverings is the lift `T` of the pair.
-/
def Listed (E : D.Quads h P) : Prop :=
  ∀ α,
    ∃ b : Arc P h,
      b.e = D.src α ∧
        b.f = D.tgt α ∧
          b.J = Ioo (E.lo α) (E.hi α) ∧
            b.wid = D.XH α.1 + 2 ∧ ∀ z ∈ S (h (D.src α)), E.M' α z = b.T z

/--
the pair of ideal intervals `b` is the oriented arc `α` of the diagram, up to a deck transformation
-/
def Is (E : D.Quads h P) (b : Arc P h) (α : Fin D.m × Bool) : Prop :=
  D.src α = b.e ∧
    D.tgt α = b.f ∧ D.XH α.1 = b.wid - 2 ∧ ∃ n : ℤ, b.J = Ioo (E.lo α + n) (E.hi α + n)

/--
**Completeness.** Every pair of ideal intervals `I ≠ J` over the ends `K i`, `K j` with `W(I, J) >
2` is exactly one oriented arc of the diagram, and its weight is `W(I, J) - 2`. So a pair that is
not
listed has `W(I, J) ≤ 2`. -/
def Complete (E : D.Quads h P) : Prop :=
  ∀ b : Arc P h, 2 < b.wid → ∃! α, Is E b α

end defs

/-! ## Shifted rectangles -/

section
variable {ι : Type*} {Y : Set ℂ} {F : ι → Filter ℂ} {P : ι → ℂ → ℂ} {h : ι → ℝ}

lemma bx_shift {W : ℝ} {w : ℂ} : w ∈ Qd (W - 2) ↔ w + 1 ∈ Bx W := by
  have e : w ∈ Qd (W - 2) ↔ w.re ∈ Ioo (-1) (W - 2 + 1) ∧ w.im ∈ Ioo 0 1 := Iff.rfl
  have e' : w + 1 ∈ Bx W ↔ (w + 1).re ∈ Ioo 0 W ∧ (w + 1).im ∈ Ioo 0 1 := Iff.rfl
  rw [e, e']; simp only [add_re, one_re, add_im, one_im, add_zero, mem_Ioo]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩

lemma shift_mid {W : ℝ} {w : ℂ} (hw : w ∈ Bx (W - 2)) :
    w + 1 ∈ Bx W ∧ (w + 1).re ∈ Ioo 1 (W - 1) :=
  by
  refine ⟨bx_shift.1 (Bx_sub_Qd _ hw), ?_⟩
  have := hw.1
  simp only [mem_preimage, mem_Ioo] at this
  simp only [add_re, one_re, mem_Ioo]; constructor <;> linarith [this.1, this.2]

lemma rot_shift (W : ℝ) (w : ℂ) : rot (W - 2) w + 1 = rt W (w + 1) := by
  simp only [rot, rt]; push_cast; ring

lemma OR.bij {a : Arc P h} (o : OR a) :
    BijOn (fun w => o.Φ (w + 1)) (Qd (o.W - 2)) (S (h a.e)) :=
  by
  refine
    ⟨fun w hw => o.m (bx_shift.1 hw), fun w hw w' hw' e => ?_, fun z hz =>
      ⟨o.Ψ z - 1, bx_shift.2 (by rw [sub_add_cancel]; exact o.m' hz), by
        simp only [sub_add_cancel]; exact o.r z hz⟩⟩
  have := congrArg o.Ψ e
  simp only [o.l _ (bx_shift.1 hw), o.l _ (bx_shift.1 hw')] at this
  exact add_right_cancel this

lemma OR.inv {a : Arc P h} (o : OR a) {z : ℂ} (hz : z ∈ S (h a.e)) :
    invFunOn (fun w => o.Φ (w + 1)) (Qd (o.W - 2)) z = o.Ψ z - 1 :=
  by
  have h1 : o.Ψ z - 1 ∈ Qd (o.W - 2) := bx_shift.2 (by rw [sub_add_cancel]; exact o.m' hz)
  have h2 := o.bij.injOn.leftInvOn_invFunOn h1
  simp only [sub_add_cancel, o.r z hz] at h2
  exact h2

variable (H : Sys Y F P h) {m : ℕ} (A : Fin m → Arc P h) (R : ∀ k, Rec (A k))

lemma orr_bar (k : Fin m) (b : Bool) {w : ℂ} (hw : w ∈ Bx (R k).W) :
    (orr H A R (k, !b)).Φ (rt (R k).W w) =
      (ori H.pos A (k, b)).T ((orr H A R (k, b)).Φ w) :=
  by
  cases b
  · exact ((A k).L.l _ ((R k).q.m (rt_bx hw))).symm
  · change (A k).T ((R k).Φ (rt (R k).W (rt (R k).W w))) = _; rw [rt_rt]; rfl

lemma ori_bar_e (k : Fin m) (b : Bool) : (ori H.pos A (k, !b)).e = (ori H.pos A (k, b)).f :=
  by cases b <;> rfl

lemma ori_rel (u : Fin m × Bool) : (ori H.pos A u).Rel H.pos (A u.1) := by
  obtain ⟨k, _ | _⟩ := u
  · exact .inr (Arc.Eqv.refl _)
  · exact .inl (Arc.Eqv.refl _)

lemma middle_rects {n : ℕ} {k : Fin n → Fin m} (hA : ∀ i j, i ≠ j → ¬(A i).Rel H.pos (A j))
    (hk : Injective k) (hW : ∀ a, 2 < (R (k a)).W) :
    Rects Y (fun a => (R (k a)).W - 2) fun a w => P (A (k a)).e ((R (k a)).Φ (w + 1)) :=
  by
  refine
    ⟨fun a => by linarith [hW a], fun a =>
      (H.af _).diff.comp ((R (k a)).q.d.comp (by fun_prop) fun w hw => (shift_mid hw).1)
        fun w hw => (R (k a)).q.m (shift_mid hw).1,
      fun a w hw w' hw' e => ?_, fun a w hw =>
      (H.af _).maps ((R (k a)).q.m (shift_mid hw).1), fun a b hab => ?_⟩
  · exact
      add_right_cancel
        (meet_self H (R (k a)) (shift_mid hw).1 (shift_mid hw').1 (shift_mid hw).2
          (shift_mid hw').2 e)
  · rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
    exact
      hA _ _ (fun h => hab (hk h))
        (meet_rel H (R (k a)) (R (k b)) (shift_mid hw).1 (shift_mid hw').1 (shift_mid hw).2
          (shift_mid hw').2 e.symm)

include H in
/-- a vertical line of the middle part joins the two ends -/
lemma mid_joins {k : Fin m} {x : ℝ} (hx : x ∈ Ioo 0 ((R k).W - 2)) :
    (A k).Joins fun y => P (A k).e ((R k).Φ ((x + y * I : ℂ) + 1)) :=
  by
  have := (R k).joins H (x := x + 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine this.congr fun y _ => ?_
  congr 2; push_cast; ring
end

section
variable {U : Set ℂ} {p : ℕ} [NeZero p] {K : ZMod p → Set ℂ} {h : ZMod p → ℝ}
  {P : ZMod p → ℂ → ℂ} {h₀ : ℝ} {P₀ : ℂ → ℂ}

/-- a pair of ideal intervals over ends `K i`, `K j` as a pair of the whole system of ends
-/
def up (P₀ : ℂ → ℂ) (h₀ : ℝ) (b : Arc P h) : Arc (allP P P₀) (allh h h₀) :=
  ⟨some b.e, some b.f, b.T, b.T', b.L, b.N⟩

omit [NeZero p] in
lemma exists_down (a : Arc (allP P P₀) (allh h h₀)) {i j : ZMod p} (he : a.e = some i)
    (hf : a.f = some j) : ∃ b : Arc P h, b.e = i ∧ b.f = j ∧ up P₀ h₀ b = a :=
  by
  obtain ⟨e, f, T, T', L, N⟩ := a
  obtain rfl : e = some i := he
  obtain rfl : f = some j := hf
  exact ⟨⟨i, j, T, T', L, N⟩, rfl, rfl, rfl⟩

open scoped Classical in
/-- the hypotheses on the family -/
structure Fam (H : Sys (U \ ⋃ i, K i) (allF U K) (allP P P₀) (allh h h₀)) {m : ℕ}
    (A : Fin m → Arc (allP P P₀) (allh h h₀)) (E : Option (ZMod p) → ℝ) : Prop where
  neq : ∀ i j, i ≠ j → ¬(A i).Rel H.pos (A j)
  norm : ∀ k, (A k).e = none → (A k).f = none
  nonneg : ∀ e, 0 ≤ E e
  sel :
    ∀ e,
      1 / allh h h₀ e ≤
        E e +
          ∑ k, ((if (A k).e = e then 1 else 0) + (if (A k).f = e then 1 else 0)) * (A k).ell

open scoped Classical in
private lemma incidence_bounds
    (H : Sys (U \ ⋃ i, K i) (allF U K) (allP P P₀) (allh h h₀)) {m : ℕ}
    {A : Fin m → Arc (allP P P₀) (allh h h₀)} {E : Option (ZMod p) → ℝ} (G : Fam H A E)
    (R : ∀ k, Rec (A k)) (κ : Finset (Fin m)) {C : ℝ}
    (hcard : (κ.filter fun k => 2 < (R k).W ∧ (A k).e ≠ none ∧ (A k).f ≠ none).card ≤ 3 * p)
    (herr : ∑ e, E e + 4 * m + 2 * ∑ k ∈ Finset.univ.filter (· ∉ κ), (A k).ell ≤ C * p) :
    let L := κ.filter fun k => 2 < (R k).W ∧ (A k).e ≠ none
    let Hs := L.filter fun k => (A k).f ≠ none
    let Vs := L.filter fun k => ¬(A k).f ≠ none
    ∀ (kh : Fin Hs.card ≃ Hs) (kv : Fin Vs.card ≃ Vs)
      (hs ht : Fin Hs.card → ZMod p) (vs : Fin Vs.card → ZMod p),
      (∀ a, (A (kh a)).e = some (hs a)) → (∀ a, (A (kh a)).f = some (ht a)) →
      (∀ a, (A (kv a)).e = some (vs a)) →
      let W := fun i : ZMod p =>
        (∑ a with hs a = i, ((R (kh a)).W - 2)) +
          (∑ a with ht a = i, ((R (kh a)).W - 2)) + ∑ a with vs a = i, ((R (kv a)).W - 2)
      Hs.card ≤ 3 * p ∧ (∀ i, W i ≤ 1 / h i) ∧ (∑ i, (1 / h i - W i)) ≤ C * p := by
  let L := κ.filter fun k => 2 < (R k).W ∧ (A k).e ≠ none
  let Hs := L.filter fun k => (A k).f ≠ none
  let Vs := L.filter fun k => ¬(A k).f ≠ none
  dsimp only
  intro kh kv hs ht vs hse hte vse
  have hLm : ∀ k ∈ L, k ∈ κ ∧ 2 < (R k).W ∧ (A k).e ≠ none :=
    fun k hk => Finset.mem_filter.1 hk
  have hVm : ∀ a, (kv a : Fin m) ∈ L ∧ (A (kv a)).f = none := fun a => by
    obtain ⟨ha, hf⟩ := Finset.mem_filter.1 (kv a).property
    exact ⟨ha, not_not.1 hf⟩
  -- sums over the listed arcs
  have sumh : ∀ g : Fin m → ℝ, ∑ a, g (kh a) = ∑ k ∈ Hs, g k := fun g => (Equiv.sum_comp kh fun x
      : Hs => g x).trans (Finset.sum_coe_sort Hs g)
  have sumv : ∀ g : Fin m → ℝ, ∑ a, g (kv a) = ∑ k ∈ Vs, g k := fun g => (Equiv.sum_comp kv fun x
      : Vs => g x).trans (Finset.sum_coe_sort Vs g)
  let c : Fin m → Option (ZMod p) → ℝ := fun k e => (if (A k).e = e then 1 else 0) + (if (A k).f =
      e then 1 else 0)
  have T : ∀ i : ZMod p, (∑ a with hs a = i, ((R (kh a)).W - 2)) + (∑ a with ht a = i,
      ((R (kh a)).W - 2)) + ∑ a with vs a = i, ((R (kv a)).W - 2) = ∑ k ∈ L, c k (some i)
      * ((R k).W - 2) := fun i => by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ←
        Finset.sum_filter_add_sum_filter_not L (fun k => (A k).f ≠ none), ← Finset.sum_add_distrib]
    congr 1
    · rw [← sumh fun k => c k (some i) * ((R k).W - 2)]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [c, hse a, hte a, Option.some.injEq]; split_ifs <;> ring
    · rw [← sumv fun k => c k (some i) * ((R k).W - 2)]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [c, vse a, (hVm a).2, Option.some.injEq, reduceCtorEq, ite_false]; split_ifs <;>
          ring
  have hcard' : Hs.card ≤ 3 * p := by
    refine le_trans (Finset.card_le_card fun k hk => ?_) hcard
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    obtain ⟨h3, h4, h5⟩ := hLm k h1
    exact Finset.mem_filter.2 ⟨h3, h4, h5, h2⟩
  have hinc : ∀ i : ZMod p, ∑ k ∈ L, c k (some i) * ((R k).W - 2) ≤ 1 / h i := fun i => by
    convert inc H A R G.neq L (fun k hk => (hLm k hk).2.1) (some i) using 2 <;> first | rfl |
        (simp only [c]; split_ifs <;> rfl)
  have herr' : ∑ i : ZMod p, (1 / h i - ∑ k ∈ L, c k (some i) * ((R k).W - 2)) ≤ C * p := by
    refine le_trans ?_ herr
    have e1 : ∀ i : ZMod p, 1 / h i - ∑ k ∈ L, c k (some i) * ((R k).W - 2) ≤ E (some i) + ∑ k,
        c k (some i) * ((A k).ell - if k ∈ L then (R k).W - 2 else 0) := fun i => by
      have h1 : 1 / h i ≤ E (some i) + ∑ k, c k (some i) * (A k).ell := G.sel (some i)
      have h2 : ∑ k ∈ L, c k (some i) * ((R k).W - 2) = ∑ k, c k (some i) * (if k ∈ L then (R k).W
          - 2 else 0) := by
        simp only [mul_ite, mul_zero]; rw [← Finset.sum_filter]; simp
      rw [h2]; simp only [mul_sub, Finset.sum_sub_distrib]; linarith
    refine (Finset.sum_le_sum fun i _ => e1 i).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm, Fintype.sum_option]
    have h0 := G.nonneg none
    have e2 : ∀ k, ∑ i : ZMod p, c k (some i) * ((A k).ell - if k ∈ L then (R k).W - 2 else 0)
        ≤ 4 + if k ∉ κ then 2 * (A k).ell else 0 := fun k => by
      rw [← Finset.sum_mul]
      have hl : 0 < (A k).ell := Arc.ell_pos H _
      have hlW : (A k).ell ≤ (R k).W := (R k).ell_le (H.pos _)
      have one : ∀ x : Option (ZMod p), ∑ i : ZMod p, (if x = some i then (1 : ℝ) else 0) = if x =
          none then 0 else 1 := fun x => by rcases x with _ | j <;> simp
      have hc : ∑ i : ZMod p, c k (some i) = (if (A k).e = none then 0 else 1) + if (A k).f =
          none then 0 else 1 := by
        simp only [c]; rw [Finset.sum_add_distrib, one, one]
      rw [hc]
      by_cases he : (A k).e = none
      · rw [ite_eq_left he, ite_eq_left (G.norm k he)]
        split_ifs <;> linarith
      · rw [ite_eq_right he]
        have c0 : (0 : ℝ) ≤ if (A k).f = none then 0 else 1 := by split_ifs <;> norm_num
        have c1 : (if (A k).f = none then 0 else 1 : ℝ) ≤ 1 := by split_ifs <;> norm_num
        generalize (if (A k).f = none then 0 else 1 : ℝ) = x at c0 c1
        by_cases hk : k ∈ κ
        · rw [ite_eq_right (not_not.2 hk)]
          have : ((A k).ell - if k ∈ L then (R k).W - 2 else 0) ≤ 2 := by
            split_ifs with hkL
            · linarith
            · have : ¬ 2 < (R k).W := fun h2 => hkL (Finset.mem_filter.2 ⟨hk, h2, he⟩)
              linarith
          nlinarith
        · rw [ite_eq_left hk, ite_eq_right fun h => hk (hLm k h).1]; nlinarith
    have h3 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => e2 k
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Finset.sum_filter, ← Finset.mul_sum] at h3
    simp only [nsmul_eq_mul] at h3
    linarith
  refine ⟨hcard', fun i => ?_, ?_⟩
  · rw [T]
    exact hinc i
  · simp only [T]
    exact herr'

private lemma ends_ne_none_of_ori {ι : Type*} {P' : Option ι → ℂ → ℂ} {h' : Option ι → ℝ}
    (hp : ∀ e, 0 < h' e) {m : ℕ} (A : Fin m → Arc P' h') {k : Fin m} {s : Bool} {i j : ι}
    (he : (ori hp A (k, s)).e = some i) (hf : (ori hp A (k, s)).f = some j) :
    (A k).e ≠ none ∧ (A k).f ≠ none := by
  constructor <;> cases s
  · intro h; rw [show (A k).e = some j from hf] at h; cases h
  · intro h; rw [show (A k).e = some i from he] at h; cases h
  · intro h; rw [show (A k).f = some i from he] at h; cases h
  · intro h; rw [show (A k).f = some j from hf] at h; cases h

open scoped Classical in
/-- **Assembly.** -/
theorem build (hQ : QuadMap) (H : Sys (U \ ⋃ i, K i) (allF U K) (allP P P₀) (allh h h₀)) {m : ℕ}
    {A : Fin m → Arc (allP P P₀) (allh h h₀)} {E : Option (ZMod p) → ℝ} (G : Fam H A E)
    (R : ∀ k, Rec (A k)) (κ : Finset (Fin m)) {C : ℝ} (hcard : (κ.filter fun k => 2 < (R k).W ∧ (A
        k).e ≠ none ∧ (A k).f ≠ none).card ≤ 3 * p)
    (herr : ∑ e, E e + 4 * m + 2 * ∑ k ∈ Finset.univ.filter (· ∉ κ), (A k).ell ≤ C * p) :
    ∃ (D : Canon U K (fun i => 1 / h i) C) (Q : D.Quads h P), (∀ a, 0 < D.XH a) ∧ Listed Q ∧
      ∀ b : Arc P h, (∃ k ∈ κ, (up P₀ h₀ b).Rel H.pos (A k)) → 2 < b.wid → ∃! α, Is Q b α := by
  set L := κ.filter fun k => 2 < (R k).W ∧ (A k).e ≠ none with hL
  set Hs := L.filter fun k => (A k).f ≠ none with hHs
  set Vs := L.filter fun k => ¬ (A k).f ≠ none with hVs
  let kh : Fin Hs.card ≃ Hs := Hs.equivFin.symm
  let kv : Fin Vs.card ≃ Vs := Vs.equivFin.symm
  have hLm : ∀ k ∈ L, k ∈ κ ∧ 2 < (R k).W ∧ (A k).e ≠ none := fun k hk => Finset.mem_filter.1 hk
  have hHm : ∀ a, (kh a : Fin m) ∈ L ∧ (A (kh a)).f ≠ none :=
      fun a => Finset.mem_filter.1 (kh a).property
  have hVm : ∀ a, (kv a : Fin m) ∈ L ∧ (A (kv a)).f = none :=
      fun a => by simpa using Finset.mem_filter.1 (kv a).property
  choose hs hse using fun a => Option.ne_none_iff_exists'.1 (hLm _ (hHm a).1).2.2
  choose ht hte using fun a => Option.ne_none_iff_exists'.1 (hHm a).2
  choose vs vse using fun a => Option.ne_none_iff_exists'.1 (hLm _ (hVm a).1).2.2
  have injh : Injective fun a => (kh a : Fin m) := Subtype.val_injective.comp kh.injective
  have injv : Injective fun a => (kv a : Fin m) := Subtype.val_injective.comp kv.injective
  have hne : ∀ a b, (kh a : Fin m) ≠ kv b := fun a b e => (hHm a).2 (by rw [e]; exact (hVm b).2)
  have rh := middle_rects H A R (k := fun a => (kh a : Fin m)) G.neq injh fun a => (hLm _ (hHm
      a).1).2.1
  have rv := middle_rects H A R (k := fun a => (kv a : Fin m)) G.neq injv fun a => (hLm _ (hVm
      a).1).2.1
  have nb : ∀ i O, IsOpen O → K i ⊆ O → O ∈ allF U K (some i) := fun i O o1 o2 => o1.mem_nhdsSet.2
      o2
  obtain ⟨hcard', hinc, herr'⟩ := incidence_bounds H G R κ hcard herr kh kv hs ht vs hse hte vse
  let D : Canon U K (fun i => 1 / h i) C := {
      m := Hs.card
      n := Vs.card
      XH := fun a => (R (kh a)).W - 2
      XV := fun a => (R (kv a)).W - 2
      qh := fun a w => allP P P₀ (A (kh a)).e ((R (kh a)).Φ (w + 1))
      qv := fun a w => allP P P₀ (A (kv a)).e ((R (kv a)).Φ (w + 1))
      rh := rh
      rv := rv
      hv := fun a b => by
        rw [disjoint_left]
        rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
        exact G.neq _ _ (hne a b) (meet_rel H (R (kh a)) (R (kv b)) (shift_mid hw).1 (shift_mid
            hw').1 (shift_mid hw).2 (shift_mid hw').2 e.symm)
      hs := hs
      ht := ht
      vs := vs
      h_start := fun a x hx O o1 o2 => ((mid_joins H A R hx).ends H).1 O (by
          rw [hse a]; exact nb _ O o1 o2)
      h_end := fun a x hx O o1 o2 => ((mid_joins H A R hx).ends H).2 O
        (by rw [hte a]; exact nb _ O o1 o2)
      v_start := fun a x hx O o1 o2 => ((mid_joins H A R hx).ends H).1 O (by
          rw [vse a]; exact nb _ O o1 o2)
      v_end := fun a x hx B b1 b2 => ((mid_joins H A R hx).ends H).2 Bᶜ (by rw [(hVm a).2]; exact
          ⟨B, b1, b2, subset_rfl⟩)
      card := hcard'
      inc := hinc
      err := herr' }
  let u : Fin D.m × Bool → Fin m × Bool := fun α => (kh α.1, α.2)
  have hsrc : ∀ α, (ori H.pos A (u α)).e = some (D.src α) :=
    by rintro ⟨a, _ | _⟩; exacts [hte a, hse a]
  have htgt : ∀ α, (ori H.pos A (u α)).f = some (D.tgt α) :=
    by rintro ⟨a, _ | _⟩; exacts [hse a, hte a]
  have hhs : ∀ α, h (D.src α) = allh h h₀ (ori H.pos A (u α)).e := fun α => by rw [hsrc]; rfl
  have hht : ∀ α, h (D.tgt α) = allh h h₀ (ori H.pos A (u α)).f := fun α => by rw [htgt]; rfl
  have hPs : ∀ α, P (D.src α) = allP P P₀ (ori H.pos A (u α)).e := fun α => by rw [hsrc]; rfl
  have hPt : ∀ α, P (D.tgt α) = allP P P₀ (ori H.pos A (u (D.bar α))).e :=
      fun α => by rw [hsrc, D.src_bar]; rfl
  have hX : ∀ α, D.XH α.1 = (orr H A R (u α)).W - 2 := fun α => by rw [orr_W H A R]
  have hu : Injective u := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ e
    simp only [u, Prod.mk.injEq] at e
    rw [injh e.1, e.2]
  let Φ : Fin D.m × Bool → ℂ → ℂ := fun α w => (orr H A R (u α)).Φ (w + 1)
  have hinv : ∀ α, ∀ z ∈ S (h (D.src α)), invFunOn (Φ α) (Qd (D.XH α.1)) z = (orr H A R (u α)).Ψ z
      - 1 := fun α z hz => by
    rw [hX]; exact (orr H A R (u α)).inv (by rw [← hhs]; exact hz)
  have hM : ∀ α, ∀ z ∈ S (h (D.src α)), Φ (D.bar α) (rot (D.XH α.1) (invFunOn (Φ α)
      (Qd (D.XH α.1)) z)) = (ori H.pos A (u α)).T z := fun α z hz => by
    rw [hinv α z hz]
    have hz' : z ∈ S (allh h h₀ (ori H.pos A (u α)).e) := by rw [← hhs]; exact hz
    have h1 := (orr H A R (u α)).m' hz'
    rw [orr_W H A R] at h1
    change (orr H A R (kh α.1, !α.2)).Φ (rot ((R (kh α.1)).W - 2) _ + 1) = _
    rw [rot_shift, sub_add_cancel, orr_bar H A R (kh α.1) α.2 h1]
    exact congrArg _ ((orr H A R (u α)).r z hz')
  let Q : D.Quads h P := {
      Φ := Φ
      lo := fun α => (orr H A R (u α)).lo
      hi := fun α => (orr H A R (u α)).hi
      lt := fun α => (orr H A R (u α)).lt
      hol := fun α => by
        refine (orr H A R (u α)).d.comp (by fun_prop) fun w hw => ?_
        rw [hX] at hw; exact bx_shift.1 hw
      bij := fun α => by rw [hX, hhs]; exact (orr H A R (u α)).bij
      base := fun a w hw => by
        change P (D.src (a, true)) _ = _
        rw [hPs]; rfl
      turn := fun α w hw => by
        have h1 : w + 1 ∈ Bx (R (kh α.1)).W := bx_shift.1 hw
        rw [hPt, hPs]
        change allP P P₀ (ori H.pos A (kh α.1, !α.2)).e ((orr H A R (kh α.1, !α.2)).Φ (rot ((R (kh
            α.1)).W - 2) w + 1)) = _
        rw [rot_shift, orr_bar H A R (kh α.1) α.2 h1, ori_bar_e H A]
        exact (ori H.pos A (u α)).L.c _ ((orr H A R (u α)).m (by rw [orr_W H A R]; exact h1))
      bot := fun α x => by
        rw [hhs]
        refine ((orr H A R (u α)).bot x).congr' (eventually_mem_nhdsWithin.mono fun z hz => ?_)
        beta_reduce; rw [hinv α z (by rw [hhs]; exact hz)]; simp
      top := fun α x hx => by
        obtain ⟨v, hv⟩ := (ori H.pos A (u α)).up H ((orr H A R (u α)).J_eq.superset hx)
        have h1 := (continuous_im.tendsto _).comp (hv.mono_right nhdsWithin_le_nhds)
        rw [ofReal_im] at h1
        rw [hhs]
        exact h1.congr' (eventually_mem_nhdsWithin.mono fun z hz => (congrArg Complex.im (hM α z
            (by rw [hhs]; exact hz))).symm)
      out := fun α x hx => by
        have h1 := (ori H.pos A (u α)).out H (orr H A R (u α)).J_eq hx
        rw [hhs, hht]
        exact h1.congr' (eventually_mem_nhdsWithin.mono fun z hz => (congrArg Complex.im (hM α z
            (by rw [hhs]; exact hz))).symm)
      leaf_start := fun α x hx => by
        rw [hX] at hx
        obtain ⟨v, hv⟩ := (orr H A R (u α)).start (x + 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have h1 := (continuous_im.tendsto _).comp (hv.mono_right nhdsWithin_le_nhds)
        rw [ofReal_im] at h1
        refine h1.congr fun y => ?_
        simp only [Function.comp, Φ]; congr 2; push_cast; ring
      leaf_end := fun α x hx => by
        rw [hX] at hx
        obtain ⟨v, hv, h1⟩ := (orr H A R (u α)).fin (x + 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have h2 := h1.mono_right nhdsWithin_le_nhds
        have e : ∀ y : ℝ, (orr H A R (u α)).Φ (((x + 1 : ℝ) : ℂ) + y * I) = Φ α (x + y * I) :=
            fun y => by simp only [Φ]; congr 1; push_cast; ring
        simp only [e] at h2
        constructor
        · have h3 := (continuous_im.tendsto _).comp h2
          rw [hhs]; simpa [Function.comp_def] using h3
        · have h3 := ((continuous_infDist_pt (Ioo (orr H A R (u α)).lo (orr H A R (u
            α)).hi)).tendsto _).comp ((continuous_re.tendsto _).comp h2)
          have e' : infDist ((v : ℂ) + allh h h₀ (ori H.pos A (u α)).e * I).re (Ioo (orr H A R (u
              α)).lo (orr H A R (u α)).hi) = 0 := by
            rw [show ((v : ℂ) + allh h h₀ (ori H.pos A (u α)).e * I).re = v by simp]; exact
                infDist_zero_of_mem hv
          rw [e'] at h3; exact h3
      disj := fun α β hαβ n hn => by
        rw [disjoint_left]
        rintro x hx ⟨hx1, hx2⟩
        have k1 : x ∈ (ori H.pos A (u α)).J := (orr H A R (u α)).J_eq.superset hx
        have k2 : x + ((-n : ℤ) : ℝ) ∈ (ori H.pos A (u β)).J := (orr H A R (u β)).J_eq.superset
            ⟨by push_cast; linarith, by push_cast; linarith⟩
        have h1 := Arc.eqv_of_meet H (by rw [hsrc, hsrc, hαβ]) k1 k2
        have h2 : α = β := by by_contra h2; exact ori_neq H G.neq _ _ (fun h => h2 (hu h)) h1
        subst h2
        have h3 := H.trans_disj (ori H.pos A (u α)).L (ori H.pos A (u α)).N k1 k2
        exact hn.elim (fun hn => hn rfl) fun hn => hn (by omega) }
  refine ⟨D, Q, fun a => by have := (hLm _ (hHm a).1).2.1; change 0 < (R (kh a)).W - 2; linarith,
      fun α => ?_, fun b ⟨k, hk, hr⟩ hb => ?_⟩
  · obtain ⟨b, b1, b2, b3⟩ := exists_down (ori H.pos A (u α)) (hsrc α) (htgt α)
    have hJ : b.J = (ori H.pos A (u α)).J := by rw [← b3]; rfl
    have hwd : b.wid = (ori H.pos A (u α)).wid := by rw [← b3]; rfl
    refine ⟨b, b1, b2, hJ.trans (orr H A R (u α)).J_eq, ?_, fun z hz => ?_⟩
    · rw [hwd, (ori_rel H A (u α)).wid H hQ, (R (u α).1).wid]; change _ = (R (kh α.1)).W - 2 + 2;
        ring
    · refine (hM α z hz).trans ?_
      rw [← b3]; rfl
  · obtain ⟨s, hs'⟩ : ∃ s, (up P₀ h₀ b).Eqv (ori H.pos A (k, s)) := by
      exact hr.elim (fun hr => ⟨true, hr⟩) fun hr => ⟨false, hr⟩
    have hW : (R k).W = b.wid := by rw [← (R k).wid, ← hr.wid H hQ]; rfl
    have he : (ori H.pos A (k, s)).e = some b.e := hs'.1.symm
    have hf : (ori H.pos A (k, s)).f = some b.f := hs'.2.1.symm
    obtain ⟨he', hf'⟩ := ends_ne_none_of_ori H.pos A he hf
    have hk' : k ∈ Hs :=
      Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hk, by rw [hW]; exact hb, he'⟩, hf'⟩
    have hu0 : u (kh.symm ⟨k, hk'⟩, s) = (k, s) := by simp only [u, Equiv.apply_symm_apply]
    obtain ⟨n, hn⟩ := hs'.J
    refine ⟨(kh.symm ⟨k, hk'⟩, s), ⟨?_, ?_, ?_, -n, ?_⟩, ?_⟩
    · have := hsrc (kh.symm ⟨k, hk'⟩, s); rw [hu0, he] at this; exact (Option.some.inj this).symm
    · have := htgt (kh.symm ⟨k, hk'⟩, s); rw [hu0, hf] at this; exact (Option.some.inj this).symm
    · rw [hX, hu0, orr_W, ← hW]
    · ext x
      have h1 := hn x
      rw [(orr H A R (k, s)).J_eq] at h1
      change x ∈ b.J ↔ x ∈ Ioo ((orr H A R (u _)).lo + _) ((orr H A R (u _)).hi + _)
      rw [hu0]
      refine h1.symm.trans ?_
      simp only [mem_Ioo]; push_cast
      constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
    · rintro α ⟨a1, a2, a3, n', a4⟩
      by_contra hne'
      obtain ⟨x, hx⟩ := nonempty_Ioo.2 (orr H A R (u α)).lt
      have hx1 : x ∈ (ori H.pos A (u α)).J := (orr H A R (u α)).J_eq.superset hx
      have hx2 : x + n' ∈ b.J := by
        rw [a4]; change _ ∈ Ioo ((orr H A R (u α)).lo + n') ((orr H A R (u α)).hi + n')
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hx3 := (hn _).2 hx2
      refine ori_neq H G.neq (u α) (k, s) (fun h => hne' (hu (h.trans hu0.symm)))
          (Arc.eqv_of_meet H (n := n' + n) (by rw [hsrc, he, a1]) hx1 ?_)
      push_cast; rw [← add_assoc]; exact hx3
end

end MLC.CanonProof

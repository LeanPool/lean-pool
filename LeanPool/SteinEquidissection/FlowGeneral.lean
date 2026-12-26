/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Modified for Lean Pool. The port updates the imports and module layout for Lean 4.36. -/

module

public import LeanPool.SteinEquidissection.Lift
public import LeanPool.SteinEquidissection.Valued
import Mathlib.Tactic.FieldSimp

/-!
# The cancellation theorem for flows, for multigraphs of arbitrary degrees

This file proves the cancellation theorem for `K²`-valued flows (Theorem 3 of Krachun's paper)
in a form that does not require the graph to be trivalent.

Let `K` be a field with a discrete valuation whose residue characteristic is `2`, and let `f` be
a `K²`-valued flow on a finite multigraph. Fix an injective ranking `r` of the darts, and for a
vertex `v` put

`ordArea v = ∑ ω(f d, f d')`, the sum over the pairs of darts `d`, `d'` at `v` with `r d < r d'`.

For a trivalent vertex with darts `d₁, d₂, d₃` this is `± ω(f d₁, f d₂)`, the quantity `A_v` of
the paper. The weight of `v` is the minimal valuation of `ω(f d, f d')` over all pairs of darts
at `v`. The theorem (`sum_ordArea_mem_lvl`) states that if every weight is at least `m`, then
the sum of `ordArea v` over the vertices of weight exactly `m` has valuation at least `m + 1`.

The proof follows the paper: it is an induction on `m` for integral flows. Vertices having a
primitive dart are handled by the residue quadratic form `q(s₁, s₂) = s₁ s₂` in an adapted basis
of the lattice attached to the vertex (Proposition 7), and the remaining vertices by clearing the
primitive darts with a lifted residue flow (the support-preserving extension of Krachun's
Proposition 8 in `exists_flow_lift`) and dividing by `π`.
-/

@[expose] public section

namespace SteinEquidissection

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  {val : Valuation K Γ₀} {π : K}
variable {V E : Type*}

/-- The ordered area at the vertex `v`: the sum of `ω(f d, f d')` over the pairs of darts `d`,
`d'` at `v` with `r d < r d'`. -/
def ordArea [Fintype E] [DecidableEq V] (src dst : E → V) (r : E × Bool → ℕ)
    (f : E × Bool → K × K) (v : V) : K :=
  ∑ d ∈ dartsAt src dst v, ∑ d' ∈ dartsAt src dst v,
    if r d < r d' then areaForm (f d) (f d') else 0

/-- Polarisation of the product of two sums along a ranking of the index set. -/
theorem sum_mul_sum_eq_ranked {ι R : Type*} [CommRing R] (D : Finset ι) (r : ι → ℕ)
    (hr : Function.Injective r) (s t : ι → R) :
    (∑ d ∈ D, s d) * (∑ d ∈ D, t d) =
      ∑ d ∈ D, s d * t d +
        ∑ d ∈ D, ∑ d' ∈ D, if r d < r d' then s d * t d' + s d' * t d else 0 := by
  classical
  have h1 : ∀ d d', s d * t d' =
      (if r d < r d' then s d * t d' else 0) + (if d = d' then s d * t d' else 0) +
        (if r d' < r d then s d * t d' else 0) := by
    intro d d'
    rcases lt_trichotomy (r d) (r d') with hlt | heq | hgt
    · have hne : d ≠ d' := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
      simp [hlt, hne, not_lt.2 hlt.le]
    · have heq' : d = d' := hr heq
      simp [heq']
    · have hne : d ≠ d' := fun h => by rw [h] at hgt; exact lt_irrefl _ hgt
      simp [hgt, hne, not_lt.2 hgt.le]
  have h2 : ∑ d ∈ D, ∑ d' ∈ D, (if d = d' then s d * t d' else 0) = ∑ d ∈ D, s d * t d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.sum_ite_eq D d]
    simp [hd]
  have h3 : ∑ d ∈ D, ∑ d' ∈ D, (if r d' < r d then s d * t d' else 0) =
      ∑ d ∈ D, ∑ d' ∈ D, (if r d < r d' then s d' * t d else 0) := Finset.sum_comm
  calc (∑ d ∈ D, s d) * (∑ d ∈ D, t d)
      = ∑ d ∈ D, ∑ d' ∈ D, s d * t d' := Finset.sum_mul_sum _ _ _ _
    _ = ∑ d ∈ D, ∑ d' ∈ D, ((if r d < r d' then s d * t d' else 0) +
          (if d = d' then s d * t d' else 0) + (if r d' < r d then s d * t d' else 0)) :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun d' _ => h1 d d'
    _ = ∑ d ∈ D, ∑ d' ∈ D, (if r d < r d' then s d * t d' else 0) + ∑ d ∈ D, s d * t d +
          ∑ d ∈ D, ∑ d' ∈ D, (if r d < r d' then s d' * t d else 0) := by
        simp only [Finset.sum_add_distrib]
        rw [h2, h3]
    _ = _ := by
        rw [add_comm (∑ d ∈ D, ∑ d' ∈ D, (if r d < r d' then s d * t d' else 0)), add_assoc,
          ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d' _ => ?_
        split_ifs <;> simp

/-- A vertex is *touched* if it is the source of a dart with a primitive label. -/
def Touched [Fintype E] [DecidableEq V] (val : Valuation K Γ₀) (π : K) (src dst : E → V)
    (f : E × Bool → K × K) (v : V) : Prop :=
  ∃ d ∈ dartsAt src dst v, PrimVec val π (f d)

/-- Adapted bases at the touched vertices: for every touched vertex `v`, a unimodular basis
`a v, b v` of `𝒪²` such that all labels at `v` lie in the lattice `𝒪 (a v) + π ^ m 𝒪 (b v)`, and
such that the two endpoints of an edge with a primitive label carry the same basis. At the
untouched vertices both vectors vanish. -/
structure ClassData [Fintype E] [DecidableEq V] (val : Valuation K Γ₀) (π : K) (src dst : E → V)
    (f : E × Bool → K × K) (m : ℤ) where
  /-- The first basis vector, spanning the lattice modulo `π ^ m`. -/
  a : V → K × K
  /-- The second basis vector. -/
  b : V → K × K
  lvl_a : ∀ v, LvlVec val π 0 (a v)
  lvl_b : ∀ v, LvlVec val π 0 (b v)
  area : ∀ v, Touched val π src dst f v → areaForm (a v) (b v) = 1
  untouched : ∀ v, ¬ Touched val π src dst f v → a v = 0 ∧ b v = 0
  mem : ∀ v, ∀ d ∈ dartsAt src dst v, areaForm (a v) (f d) ∈ lvl val π m
  opp : ∀ e b', PrimVec val π (f (e, b')) →
    a (dartSrc src dst (e, !b')) = a (dartSrc src dst (e, b')) ∧
      b (dartSrc src dst (e, !b')) = b (dartSrc src dst (e, b'))

theorem exists_classData [Fintype E] [DecidableEq V] (h : IsDiscreteAt val π) {src dst : E → V}
    {f : E × Bool → K × K} {m : ℤ} (hint : ∀ d, LvlVec val π 0 (f d))
    (hanti : ∀ e b, f (e, !b) = -f (e, b))
    (hyp : ∀ v, ∀ d ∈ dartsAt src dst v, ∀ d' ∈ dartsAt src dst v,
      areaForm (f d) (f d') ∈ lvl val π m) :
    Nonempty (ClassData val π src dst f m) := by
  classical
  -- a primitive dart at every touched vertex
  let dv : ∀ v, Touched val π src dst f v → E × Bool := fun v hv => Classical.choose hv
  have hdv : ∀ v (hv : Touched val π src dst f v),
      dv v hv ∈ dartsAt src dst v ∧ PrimVec val π (f (dv v hv)) :=
    fun v hv => Classical.choose_spec hv
  let P : ∀ v, Touched val π src dst f v → {a : K × K // PrimVec val π a} :=
    fun v hv => primRep h m ⟨f (dv v hv), (hdv v hv).2⟩
  let aF : V → K × K := fun v => if hv : Touched val π src dst f v then (P v hv).val else 0
  let bF : V → K × K := fun v => if Touched val π src dst f v then compl val (aF v) else 0
  have haF : ∀ v (hv : Touched val π src dst f v), aF v = (P v hv).val := fun v hv => by
    simp only [aF, dite_eq_left hv]
  have haF' : ∀ v, ¬ Touched val π src dst f v → aF v = 0 := fun v hv => by
    simp only [aF, dite_eq_right hv]
  have hbF : ∀ v, Touched val π src dst f v → bF v = compl val (aF v) := fun v hv => by
    simp only [bF, ite_eq_left hv]
  have hbF' : ∀ v, ¬ Touched val π src dst f v → bF v = 0 := fun v hv => by
    simp only [bF, ite_eq_right hv]
  have hprim : ∀ v, Touched val π src dst f v → PrimVec val π (aF v) := fun v hv => by
    rw [haF v hv]; exact (P v hv).property
  refine ⟨⟨aF, bF, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro v
    by_cases hv : Touched val π src dst f v
    · exact (hprim v hv).1
    · rw [haF' v hv]; exact LvlVec.zero 0
  · intro v
    by_cases hv : Touched val π src dst f v
    · rw [hbF v hv]; exact lvlVec_compl (hprim v hv)
    · rw [hbF' v hv]; exact LvlVec.zero 0
  · intro v hv
    rw [hbF v hv]; exact areaForm_compl (hprim v hv)
  · intro v hv
    exact ⟨haF' v hv, hbF' v hv⟩
  · intro v d hd
    by_cases hv : Touched val π src dst f v
    · rw [haF v hv]
      exact h.areaForm_mem_lvl_trans (hdv v hv).2 (P v hv).property.1 (hint d)
        (primRep_rel h m _) (hyp v _ (hdv v hv).1 d hd)
    · rw [haF' v hv, areaForm_zero_left]; exact (lvl val π m).zero_mem
  · intro e b' hp
    have hp' : PrimVec val π (f (e, !b')) := by rw [hanti]; exact hp.neg
    have hv : Touched val π src dst f (dartSrc src dst (e, b')) :=
      ⟨(e, b'), (mem_dartsAt _ _ _ _).2 rfl, hp⟩
    have hv' : Touched val π src dst f (dartSrc src dst (e, !b')) :=
      ⟨(e, !b'), (mem_dartsAt _ _ _ _).2 rfl, hp'⟩
    have hrel : areaForm (f (dv _ hv')) (f (dv _ hv)) ∈ lvl val π m := by
      have r1 : areaForm (f (dv _ hv')) (f (e, !b')) ∈ lvl val π m :=
        hyp _ _ (hdv _ hv').1 _ ((mem_dartsAt _ _ _ _).2 rfl)
      have r2 : areaForm (f (e, !b')) (f (e, b')) ∈ lvl val π m := by
        rw [hanti, areaForm_neg_left, areaForm_self, neg_zero]
        exact (lvl val π m).zero_mem
      have r3 : areaForm (f (e, b')) (f (dv _ hv)) ∈ lvl val π m :=
        hyp _ _ ((mem_dartsAt _ _ _ _).2 rfl) _ (hdv _ hv).1
      have r12 := h.areaForm_mem_lvl_trans hp' (hint _) (hint _) r1 r2
      exact h.areaForm_mem_lvl_trans hp (hint _) (hint _) r12 r3
    have ha : aF (dartSrc src dst (e, !b')) = aF (dartSrc src dst (e, b')) := by
      rw [haF _ hv', haF _ hv]
      exact congrArg Subtype.val (primRep_eq h m hrel)
    exact ⟨ha, by rw [hbF _ hv', hbF _ hv, ha]⟩

section Sigma

variable [Fintype E] [DecidableEq V] {src dst : E → V} {f : E × Bool → K × K} {m : ℤ}

/-- The first coordinate of the label of `d` in the adapted basis at the source of `d`. -/
def ClassData.sig1 (C : ClassData val π src dst f m) (d : E × Bool) : K :=
  areaForm (f d) (C.b (dartSrc src dst d))

/-- The second coordinate of the label of `d` in the adapted basis at the source of `d`,
divided by `π ^ m`. -/
def ClassData.sig2 (C : ClassData val π src dst f m) (d : E × Bool) : K :=
  areaForm (C.a (dartSrc src dst d)) (f d) / π ^ m

theorem ClassData.sig1_mem (h : IsDiscreteAt val π) (C : ClassData val π src dst f m)
    (hint : ∀ d, LvlVec val π 0 (f d)) (d : E × Bool) : C.sig1 d ∈ lvl val π 0 :=
  h.areaForm_mem_lvl (hint d) (C.lvl_b _) (by omega)

theorem ClassData.sig1_mem_one (h : IsDiscreteAt val π) (C : ClassData val π src dst f m)
    (hint : ∀ d, LvlVec val π 0 (f d)) (d : E × Bool) (hnp : ¬ PrimVec val π (f d)) :
    C.sig1 d ∈ lvl val π 1 :=
  h.areaForm_mem_lvl (h.lvlVec_one_of_not_prim (hint d) hnp) (C.lvl_b _) (by omega)

theorem ClassData.sig2_mem (h : IsDiscreteAt val π) (C : ClassData val π src dst f m)
    (d : E × Bool) : C.sig2 d ∈ lvl val π 0 :=
  h.div_zpow_mem_lvl (C.mem _ d ((mem_dartsAt _ _ _ _).2 rfl)) (by omega)

theorem ClassData.zpow_mul_sig2 (h : IsDiscreteAt val π) (C : ClassData val π src dst f m)
    (d : E × Bool) : π ^ m * C.sig2 d = areaForm (C.a (dartSrc src dst d)) (f d) := by
  unfold ClassData.sig2
  field_simp [zpow_ne_zero m h.ne_zero]

theorem ClassData.areaForm_eq (h : IsDiscreteAt val π) (C : ClassData val π src dst f m) {v : V}
    (hv : Touched val π src dst f v) {d d' : E × Bool} (hd : d ∈ dartsAt src dst v)
    (hd' : d' ∈ dartsAt src dst v) :
    areaForm (f d) (f d') = π ^ m * (C.sig1 d * C.sig2 d' - C.sig2 d * C.sig1 d') := by
  have hd1 : dartSrc src dst d = v := (mem_dartsAt _ _ _ _).1 hd
  have hd2 : dartSrc src dst d' = v := (mem_dartsAt _ _ _ _).1 hd'
  have e1 := C.zpow_mul_sig2 h d
  have e2 := C.zpow_mul_sig2 h d'
  rw [hd1] at e1
  rw [hd2] at e2
  rw [areaForm_eq_of_areaForm_eq_one (C.area v hv) (f d) (f d')]
  simp only [ClassData.sig1, hd1, hd2] at e1 e2 ⊢
  linear_combination (-(areaForm (f d) (C.b v))) * e2 + (areaForm (f d') (C.b v)) * e1

/-- The label of a dart at a touched vertex in the adapted basis. -/
theorem ClassData.eq_smul_add_smul (h : IsDiscreteAt val π) (C : ClassData val π src dst f m)
    {v : V} (hv : Touched val π src dst f v) {d : E × Bool} (hd : d ∈ dartsAt src dst v) :
    f d = C.sig1 d • C.a v + (π ^ m * C.sig2 d) • C.b v := by
  have hd1 : dartSrc src dst d = v := (mem_dartsAt _ _ _ _).1 hd
  rw [C.zpow_mul_sig2 h d, ClassData.sig1, hd1]
  exact eq_smul_add_smul_of_areaForm_eq_one (C.area v hv) (f d)

theorem ClassData.sum_sig1 (C : ClassData val π src dst f m)
    (hdiv : ∀ v, ∑ d ∈ dartsAt src dst v, f d = 0) (v : V) :
    ∑ d ∈ dartsAt src dst v, C.sig1 d = 0 := by
  have h1 : ∑ d ∈ dartsAt src dst v, C.sig1 d =
      ∑ d ∈ dartsAt src dst v, areaForm (f d) (C.b v) :=
    Finset.sum_congr rfl fun d hd => by rw [ClassData.sig1, (mem_dartsAt _ _ _ _).1 hd]
  rw [h1, ← areaForm_sum_left, hdiv, areaForm_zero_left]

/-- The vertex congruence: at a touched vertex, the ordered area is congruent to
`-π ^ m ∑ q`, where `q = σ₁ σ₂` is the residue quadratic form of the labels. -/
theorem ClassData.ordArea_add_mem (h : IsDiscreteAt val π) (h2 : (2 : K) ∈ lvl val π 1)
    (C : ClassData val π src dst f m) (hint : ∀ d, LvlVec val π 0 (f d))
    (hdiv : ∀ v, ∑ d ∈ dartsAt src dst v, f d = 0) (r : E × Bool → ℕ)
    (hr : Function.Injective r) {v : V} (hv : Touched val π src dst f v) :
    ordArea src dst r f v + π ^ m * ∑ d ∈ dartsAt src dst v, C.sig1 d * C.sig2 d ∈
      lvl val π (m + 1) := by
  set D := dartsAt src dst v with hD
  have pol := sum_mul_sum_eq_ranked D r hr C.sig1 C.sig2
  rw [C.sum_sig1 hdiv v, zero_mul] at pol
  set X : K := ∑ d ∈ D, ∑ d' ∈ D, if r d < r d' then C.sig2 d * C.sig1 d' else 0 with hX
  have hXmem : X ∈ lvl val π 0 := by
    refine (lvl val π 0).sum_mem fun d _ => (lvl val π 0).sum_mem fun d' _ => ?_
    split_ifs
    · exact h.mul_mem_lvl' (C.sig2_mem h d) (C.sig1_mem h hint d') (by omega)
    · exact (lvl val π 0).zero_mem
  have hord : ordArea src dst r f v =
      π ^ m * ((∑ d ∈ D, ∑ d' ∈ D,
        if r d < r d' then C.sig1 d * C.sig2 d' + C.sig1 d' * C.sig2 d else 0) - 2 * X) := by
    unfold ordArea
    rw [hX, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d' hd' => ?_
    split_ifs
    · rw [C.areaForm_eq h hv hd hd']; ring
    · ring
  have hfin : ordArea src dst r f v + π ^ m * ∑ d ∈ D, C.sig1 d * C.sig2 d =
      2 * (π ^ m * (-X)) := by
    rw [hord]
    linear_combination (-(π ^ m)) * pol
  rw [hfin]
  refine h.mul_mem_lvl' h2 (h.mul_mem_lvl' (zpow_mem_lvl m) ((lvl val π 0).neg_mem hXmem)
    (add_zero m).symm) (by omega)

/-- The edge congruence: the two darts of an edge contribute a multiple of `π` to the sum of
the residue quadratic form. -/
theorem ClassData.edge_mem (h : IsDiscreteAt val π) (h2 : (2 : K) ∈ lvl val π 1)
    (C : ClassData val π src dst f m) (hint : ∀ d, LvlVec val π 0 (f d))
    (hanti : ∀ e b, f (e, !b) = -f (e, b)) (e : E) :
    C.sig1 (e, false) * C.sig2 (e, false) + C.sig1 (e, true) * C.sig2 (e, true) ∈
      lvl val π 1 := by
  have hf' : f (e, true) = -f (e, false) := hanti e false
  by_cases hp : PrimVec val π (f (e, false))
  · have ho := C.opp e false hp
    rw [Bool.not_false] at ho
    have e1 : C.sig1 (e, true) = -C.sig1 (e, false) := by
      simp only [ClassData.sig1]
      rw [hf', areaForm_neg_left, ho.2]
    have e2 : C.sig2 (e, true) = -C.sig2 (e, false) := by
      simp only [ClassData.sig2]
      rw [hf', areaForm_neg_right, ho.1, neg_div]
    have e3 : C.sig1 (e, false) * C.sig2 (e, false) + C.sig1 (e, true) * C.sig2 (e, true) =
        2 * (C.sig1 (e, false) * C.sig2 (e, false)) := by
      rw [e1, e2]; ring
    rw [e3]
    exact h.mul_mem_lvl' h2
      (h.mul_mem_lvl' (C.sig1_mem h hint _) (C.sig2_mem h _) (add_zero 0).symm) (by omega)
  · have hp' : ¬ PrimVec val π (f (e, true)) := by
      intro hq
      apply hp
      have := hq.neg
      rwa [hf', neg_neg] at this
    exact (lvl val π 1).add_mem
      (h.mul_mem_lvl' (C.sig1_mem_one h hint _ hp) (C.sig2_mem h _) (by omega))
      (h.mul_mem_lvl' (C.sig1_mem_one h hint _ hp') (C.sig2_mem h _) (by omega))

open scoped Classical in
/-- **The primitive part** (Proposition 7 of the paper, summed over all lattices): the ordered
areas of the touched vertices sum to an element of `π ^ (m + 1) 𝒪`. -/
theorem ClassData.sum_touched_mem [Fintype V] (h : IsDiscreteAt val π)
    (h2 : (2 : K) ∈ lvl val π 1) (C : ClassData val π src dst f m)
    (hint : ∀ d, LvlVec val π 0 (f d)) (hf : IsFlow src dst f) (r : E × Bool → ℕ)
    (hr : Function.Injective r) :
    ∑ v with Touched val π src dst f v, ordArea src dst r f v ∈ lvl val π (m + 1) := by
  set Q : E × Bool → K := fun d => C.sig1 d * C.sig2 d with hQ
  have hA : ∑ v with Touched val π src dst f v,
      (ordArea src dst r f v + π ^ m * ∑ d ∈ dartsAt src dst v, Q d) ∈ lvl val π (m + 1) :=
    (lvl val π (m + 1)).sum_mem fun v hv =>
      C.ordArea_add_mem h h2 hint hf.2 r hr (Finset.mem_filter.1 hv).2
  have hB : ∑ v with Touched val π src dst f v, ∑ d ∈ dartsAt src dst v, Q d = ∑ d, Q d := by
    rw [← sum_sum_dartsAt src dst Q, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with hv
    · rfl
    · refine (Finset.sum_eq_zero fun d hd => ?_).symm
      simp only [hQ, ClassData.sig1]
      rw [(mem_dartsAt _ _ _ _).1 hd, (C.untouched v hv).2, areaForm_zero_right, zero_mul]
  have hB' : ∑ d, Q d ∈ lvl val π 1 := by
    rw [sum_darts]
    exact (lvl val π 1).sum_mem fun e _ => C.edge_mem h h2 hint hf.1 e
  have hsplit : ∑ v with Touched val π src dst f v, ordArea src dst r f v =
      ∑ v with Touched val π src dst f v,
        (ordArea src dst r f v + π ^ m * ∑ d ∈ dartsAt src dst v, Q d) -
      π ^ m * ∑ d, Q d := by
    rw [← hB, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hsplit]
  exact (lvl val π (m + 1)).sub_mem hA (h.mul_mem_lvl' (zpow_mem_lvl m) hB' rfl)

end Sigma

section Clearing

variable [Fintype E] [DecidableEq V] {src dst : E → V} {f : E × Bool → K × K}

omit [Fintype E] in
theorem primVec_not_iff (hanti : ∀ e b, f (e, !b) = -f (e, b)) (e : E) (b : Bool) :
    PrimVec val π (f (e, !b)) ↔ PrimVec val π (f (e, b)) := by
  rw [hanti]
  refine ⟨fun hq => ?_, fun hq => hq.neg⟩
  have := hq.neg
  rwa [neg_neg] at this

/-- **Clearing the primitive darts.** If all weights are at least `m ≥ 1`, there is a flow `f'`
with values in `π 𝒪²` which agrees with `f` at the untouched vertices and has weight at least
`m + 1` at every touched vertex. It is obtained by subtracting from `f` a lifted residue flow
supported on the edges with primitive labels. -/
theorem exists_cleared [Finite V] (h : IsDiscreteAt val π) {m : ℤ} (hm : 1 ≤ m)
    (hf : IsFlow src dst f) (hint : ∀ d, LvlVec val π 0 (f d))
    (hyp : ∀ v, ∀ d ∈ dartsAt src dst v, ∀ d' ∈ dartsAt src dst v,
      areaForm (f d) (f d') ∈ lvl val π m) :
    ∃ f' : E × Bool → K × K, IsFlow src dst f' ∧ (∀ d, LvlVec val π 1 (f' d)) ∧
      (∀ v, Touched val π src dst f v → ∀ d ∈ dartsAt src dst v, ∀ d' ∈ dartsAt src dst v,
        areaForm (f' d) (f' d') ∈ lvl val π (m + 1)) ∧
      (∀ v, ¬ Touched val π src dst f v → ∀ d ∈ dartsAt src dst v, f' d = f d) := by
  classical
  obtain ⟨C⟩ := exists_classData h hint hf.1 hyp
  -- the residue labelling: first adapted coordinate of the primitive darts
  set g : E × Bool → K := fun d => if PrimVec val π (f d) then C.sig1 d else 0 with hg
  have hrest : ∀ d, C.sig1 d - g d ∈ lvl val π 1 := by
    intro d
    simp only [hg]
    split_ifs with hp
    · rw [sub_self]; exact (lvl val π 1).zero_mem
    · rw [sub_zero]; exact C.sig1_mem_one h hint d hp
  have ganti : ∀ e b, g (e, !b) = -g (e, b) := by
    intro e b
    simp only [hg, primVec_not_iff hf.1 e b]
    split_ifs with hp
    · simp only [ClassData.sig1]
      rw [hf.1, areaForm_neg_left, (C.opp e b hp).2]
    · rw [neg_zero]
  have gsupp : ∀ e b, e ∉ {e : E | PrimVec val π (f (e, false))} → g (e, b) = 0 := by
    intro e b he
    have hnp : ¬ PrimVec val π (f (e, b)) := by
      cases b
      · exact he
      · intro hq
        exact he ((primVec_not_iff hf.1 e false).1 hq)
    simp only [hg, ite_eq_right hnp]
  have gdiv : ∀ v, ∑ d ∈ dartsAt src dst v, g d ∈ lvl val π 1 := by
    intro v
    have h1 : ∑ d ∈ dartsAt src dst v, g d =
        ∑ d ∈ dartsAt src dst v, C.sig1 d - ∑ d ∈ dartsAt src dst v, (C.sig1 d - g d) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d _ => by ring
    rw [h1, C.sum_sig1 hf.2 v, zero_sub]
    exact (lvl val π 1).neg_mem ((lvl val π 1).sum_mem fun d _ => hrest d)
  obtain ⟨z, zanti, zsupp, zdiv, zg⟩ :=
    exists_flow_lift (lvl val π 1) {e : E | PrimVec val π (f (e, false))} src dst g ganti gsupp
      gdiv
  have hτ : ∀ d, C.sig1 d - z d ∈ lvl val π 1 := by
    intro d
    have h1 : C.sig1 d - z d = (C.sig1 d - g d) - (z d - g d) := by ring
    rw [h1]
    exact (lvl val π 1).sub_mem (hrest d) (zg d)
  set f' : E × Bool → K × K := fun d => f d - z d • C.a (dartSrc src dst d) with hf'
  -- the cleared labels in the adapted basis of a touched vertex
  have hdecomp : ∀ v, Touched val π src dst f v → ∀ d ∈ dartsAt src dst v,
      f' d = (C.sig1 d - z d) • C.a v + (π ^ m * C.sig2 d) • C.b v := by
    intro v hv d hd
    have hd1 : dartSrc src dst d = v := (mem_dartsAt _ _ _ _).1 hd
    simp only [hf', hd1]
    rw [sub_smul]
    nth_rewrite 1 [C.eq_smul_add_smul h hv hd]
    abel
  have hc : ∀ d, π ^ m * C.sig2 d ∈ lvl val π m := fun d =>
    h.mul_mem_lvl' (zpow_mem_lvl m) (C.sig2_mem h d) (add_zero m).symm
  refine ⟨f', ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro e b
    simp only [hf']
    rw [hf.1, zanti]
    by_cases hp : PrimVec val π (f (e, b))
    · rw [(C.opp e b hp).1]
      simp only [neg_smul]
      abel
    · have he : e ∉ {e : E | PrimVec val π (f (e, false))} := by
        intro hq
        apply hp
        cases b
        · exact hq
        · exact (primVec_not_iff hf.1 e false).2 hq
      rw [zsupp e b he]
      simp
  · intro v
    simp only [hf']
    rw [Finset.sum_sub_distrib, hf.2 v, zero_sub, neg_eq_zero]
    have h1 : ∑ d ∈ dartsAt src dst v, z d • C.a (dartSrc src dst d) =
        ∑ d ∈ dartsAt src dst v, z d • C.a v :=
      Finset.sum_congr rfl fun d hd => by rw [(mem_dartsAt _ _ _ _).1 hd]
    rw [h1, ← Finset.sum_smul, zdiv v, zero_smul]
  · intro d
    by_cases hv : Touched val π src dst f (dartSrc src dst d)
    · rw [hdecomp _ hv d ((mem_dartsAt _ _ _ _).2 rfl)]
      exact (h.lvlVec_smul (hτ d) (C.lvl_a _) (by omega)).add
        (h.lvlVec_smul (h.mem_lvl_of_le (hc d) hm) (C.lvl_b _) (by omega))
    · have hnp : ¬ PrimVec val π (f d) := fun hq => hv ⟨d, (mem_dartsAt _ _ _ _).2 rfl, hq⟩
      simp only [hf']
      rw [(C.untouched _ hv).1, smul_zero, sub_zero]
      exact h.lvlVec_one_of_not_prim (hint d) hnp
  · intro v hv d hd d' hd'
    rw [hdecomp v hv d hd, hdecomp v hv d' hd', areaForm_smul_add_smul, C.area v hv, mul_one]
    exact (lvl val π (m + 1)).sub_mem (h.mul_mem_lvl' (hτ d) (hc d') (by omega))
      (h.mul_mem_lvl' (hc d) (hτ d') (by omega))
  · intro v hv d hd
    simp only [hf']
    rw [(mem_dartsAt _ _ _ _).1 hd, (C.untouched v hv).1, smul_zero, sub_zero]

end Clearing

section Main

variable [Fintype E] [DecidableEq V] {src dst : E → V}

/-- The vertex `v` has weight at most `m`: some pair of darts at `v` has area form outside
`π ^ (m + 1) 𝒪`. -/
def AttainsLvl (val : Valuation K Γ₀) (π : K) (src dst : E → V) (f : E × Bool → K × K) (m : ℤ)
    (v : V) : Prop :=
  ∃ d ∈ dartsAt src dst v, ∃ d' ∈ dartsAt src dst v, areaForm (f d) (f d') ∉ lvl val π (m + 1)

theorem ordArea_mem_lvl {f : E × Bool → K × K} {r : E × Bool → ℕ} {j : ℤ} {v : V}
    (hv : ∀ d ∈ dartsAt src dst v, ∀ d' ∈ dartsAt src dst v,
      areaForm (f d) (f d') ∈ lvl val π j) : ordArea src dst r f v ∈ lvl val π j := by
  unfold ordArea
  refine (lvl val π j).sum_mem fun d hd => (lvl val π j).sum_mem fun d' hd' => ?_
  split_ifs
  · exact hv d hd d' hd'
  · exact (lvl val π j).zero_mem

theorem ordArea_smul (r : E × Bool → ℕ) (c : K) (f : E × Bool → K × K) (v : V) :
    ordArea src dst r (fun d => c • f d) v = c * c * ordArea src dst r f v := by
  unfold ordArea
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d' _ => ?_
  split_ifs
  · rw [areaForm_smul_left, areaForm_smul_right]; ring
  · ring

theorem ordArea_congr (r : E × Bool → ℕ) {f f' : E × Bool → K × K} {v : V}
    (hff' : ∀ d ∈ dartsAt src dst v, f' d = f d) :
    ordArea src dst r f' v = ordArea src dst r f v := by
  unfold ordArea
  refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun d' hd' => ?_
  rw [hff' d hd, hff' d' hd']

theorem isFlow_smul {f : E × Bool → K × K} (hf : IsFlow src dst f) (c : K) :
    IsFlow src dst fun d => c • f d := by
  refine ⟨fun e b => ?_, fun v => ?_⟩
  · simp only [hf.1, smul_neg]
  · rw [← Finset.smul_sum, hf.2 v, smul_zero]

theorem inv_mem_lvl : π⁻¹ ∈ lvl val π (-1) := by
  have := zpow_mem_lvl (val := val) (π := π) (-1)
  rwa [zpow_neg_one] at this

theorem IsDiscreteAt.inv_mul_inv_mul_mem_lvl_iff (h : IsDiscreteAt val π) {j k : ℤ} {x : K}
    (hk : k = j + 2) : π⁻¹ * π⁻¹ * x ∈ lvl val π j ↔ x ∈ lvl val π k := by
  have h1 : π⁻¹ * π⁻¹ = π ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, sq, mul_inv]
  have h2 : j = k + (-2) := by omega
  rw [h1, h2]
  exact h.zpow_mul_mem_lvl_iff

open scoped Classical in
/-- **The cancellation theorem for integral flows.** Let `f` be a flow with values in `𝒪²` on a
finite multigraph such that every vertex has weight at least `m`. Then the ordered areas of the
vertices of weight exactly `m` sum to an element of `π ^ (m + 1) 𝒪`. -/
theorem sum_ordArea_mem_lvl_of_integral [Fintype V] (h : IsDiscreteAt val π)
    (h2 : (2 : K) ∈ lvl val π 1) (r : E × Bool → ℕ) (hr : Function.Injective r) (m : ℕ)
    (f : E × Bool → K × K) (hf : IsFlow src dst f) (hint : ∀ d, LvlVec val π 0 (f d))
    (hyp : ∀ v, ∀ d ∈ dartsAt src dst v, ∀ d' ∈ dartsAt src dst v,
      areaForm (f d) (f d') ∈ lvl val π m) :
    ∑ v with AttainsLvl val π src dst f m v, ordArea src dst r f v ∈ lvl val π (m + 1) := by
  induction m using Nat.strong_induction_on generalizing f with
  | _ m ih =>
    obtain ⟨C⟩ := exists_classData h hint hf.1 hyp
    have hT := C.sum_touched_mem h h2 hint hf r hr
    -- the touched vertices of weight exactly `m`
    have hpart1 : ∑ v with AttainsLvl val π src dst f m v ∧ Touched val π src dst f v,
        ordArea src dst r f v ∈ lvl val π (m + 1) := by
      have hsplit : ∑ v with Touched val π src dst f v, ordArea src dst r f v =
          ∑ v with AttainsLvl val π src dst f m v ∧ Touched val π src dst f v,
            ordArea src dst r f v +
          ∑ v with ¬ AttainsLvl val π src dst f m v ∧ Touched val π src dst f v,
            ordArea src dst r f v := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun v =>
          Touched val π src dst f v) (fun v => AttainsLvl val π src dst f m v)]
        simp only [Finset.filter_filter]
        congr 1
        · exact Finset.sum_congr (Finset.filter_congr fun v _ => and_comm) fun _ _ => rfl
        · exact Finset.sum_congr (Finset.filter_congr fun v _ => and_comm) fun _ _ => rfl
      have hrest : ∑ v with ¬ AttainsLvl val π src dst f m v ∧ Touched val π src dst f v,
          ordArea src dst r f v ∈ lvl val π (m + 1) := by
        refine (lvl val π (m + 1)).sum_mem fun v hv => ordArea_mem_lvl fun d hd d' hd' => ?_
        by_contra hcon
        exact (Finset.mem_filter.1 hv).2.1 ⟨d, hd, d', hd', hcon⟩
      have : ∑ v with AttainsLvl val π src dst f m v ∧ Touched val π src dst f v,
          ordArea src dst r f v =
          ∑ v with Touched val π src dst f v, ordArea src dst r f v -
          ∑ v with ¬ AttainsLvl val π src dst f m v ∧ Touched val π src dst f v,
            ordArea src dst r f v := by
        rw [hsplit]; ring
      rw [this]
      exact (lvl val π (m + 1)).sub_mem hT hrest
    -- the untouched vertices of weight exactly `m`
    have hpart2 : ∑ v with AttainsLvl val π src dst f m v ∧ ¬ Touched val π src dst f v,
        ordArea src dst r f v ∈ lvl val π (m + 1) := by
      -- labels at untouched vertices lie in `π 𝒪²`
      have hunt : ∀ v, ¬ Touched val π src dst f v → ∀ d ∈ dartsAt src dst v,
          LvlVec val π 1 (f d) := fun v hv d hd =>
        h.lvlVec_one_of_not_prim (hint d) fun hq => hv ⟨d, hd, hq⟩
      rcases Nat.lt_or_ge m 2 with hm2 | hm2
      · refine (lvl val π (m + 1)).sum_mem fun v hv => ?_
        exfalso
        obtain ⟨⟨d, hd, d', hd', hdd'⟩, hvT⟩ := (Finset.mem_filter.1 hv).2
        exact hdd' (h.mem_lvl_of_le
          (h.areaForm_mem_lvl (hunt v hvT d hd) (hunt v hvT d' hd') rfl) (by omega))
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
        obtain ⟨f', hf'flow, hf'lvl, hf'T, hf'U⟩ :=
          exists_cleared h (m := ((k + 2 : ℕ) : ℤ)) (by omega) hf hint hyp
        set f'' : E × Bool → K × K := fun d => π⁻¹ • f' d with hf''
        have hflow'' : IsFlow src dst f'' := isFlow_smul hf'flow π⁻¹
        have hint'' : ∀ d, LvlVec val π 0 (f'' d) := fun d =>
          h.lvlVec_smul inv_mem_lvl (hf'lvl d) (by omega)
        have harea'' : ∀ d d', areaForm (f'' d) (f'' d') =
            π⁻¹ * π⁻¹ * areaForm (f' d) (f' d') := fun d d' => by
          simp only [hf'', areaForm_smul_left, areaForm_smul_right]; ring
        have htouched'' : ∀ v, Touched val π src dst f v → ∀ d ∈ dartsAt src dst v,
            ∀ d' ∈ dartsAt src dst v, areaForm (f'' d) (f'' d') ∈ lvl val π ((k : ℤ) + 1) := by
          intro v hv d hd d' hd'
          rw [harea'', h.inv_mul_inv_mul_mem_lvl_iff (k := ((k + 2 : ℕ) : ℤ) + 1) (by omega)]
          exact hf'T v hv d hd d' hd'
        have huntouched'' : ∀ v, ¬ Touched val π src dst f v → ∀ d ∈ dartsAt src dst v,
            ∀ d' ∈ dartsAt src dst v, ∀ j : ℤ,
              (areaForm (f'' d) (f'' d') ∈ lvl val π j ↔
                areaForm (f d) (f d') ∈ lvl val π (j + 2)) := by
          intro v hv d hd d' hd' j
          rw [harea'', hf'U v hv d hd, hf'U v hv d' hd']
          exact h.inv_mul_inv_mul_mem_lvl_iff rfl
        have hyp'' : ∀ v, ∀ d ∈ dartsAt src dst v, ∀ d' ∈ dartsAt src dst v,
            areaForm (f'' d) (f'' d') ∈ lvl val π (k : ℤ) := by
          intro v d hd d' hd'
          by_cases hv : Touched val π src dst f v
          · exact h.mem_lvl_of_le (htouched'' v hv d hd d' hd') (by omega)
          · rw [huntouched'' v hv d hd d' hd']
            have := hyp v d hd d' hd'
            rwa [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring] at this
        have hIH := ih k (by omega) f'' hflow'' hint'' hyp''
        have hset : ∀ v, AttainsLvl val π src dst f'' (k : ℤ) v ↔
            (AttainsLvl val π src dst f ((k + 2 : ℕ) : ℤ) v ∧ ¬ Touched val π src dst f v) := by
          intro v
          by_cases hv : Touched val π src dst f v
          · constructor
            · rintro ⟨d, hd, d', hd', hdd'⟩
              exact absurd (htouched'' v hv d hd d' hd') hdd'
            · exact fun hcon => absurd hv hcon.2
          · constructor
            · rintro ⟨d, hd, d', hd', hdd'⟩
              refine ⟨⟨d, hd, d', hd', fun hcon => hdd' ?_⟩, hv⟩
              rw [huntouched'' v hv d hd d' hd']
              rwa [show (k : ℤ) + 1 + 2 = ((k + 2 : ℕ) : ℤ) + 1 by push_cast; ring]
            · rintro ⟨⟨d, hd, d', hd', hdd'⟩, -⟩
              refine ⟨d, hd, d', hd', fun hcon => hdd' ?_⟩
              rw [huntouched'' v hv d hd d' hd'] at hcon
              rwa [show (k : ℤ) + 1 + 2 = ((k + 2 : ℕ) : ℤ) + 1 by push_cast; ring] at hcon
        have hsum : ∑ v with AttainsLvl val π src dst f'' (k : ℤ) v, ordArea src dst r f'' v =
            π⁻¹ * π⁻¹ * ∑ v with AttainsLvl val π src dst f ((k + 2 : ℕ) : ℤ) v ∧
              ¬ Touched val π src dst f v, ordArea src dst r f v := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr (Finset.filter_congr fun v _ => hset v) fun v hv => ?_
          have hvT : ¬ Touched val π src dst f v := (Finset.mem_filter.1 hv).2.2
          rw [hf'', ordArea_smul, ordArea_congr r (hf'U v hvT)]
        rw [hsum, h.inv_mul_inv_mul_mem_lvl_iff (k := ((k + 2 : ℕ) : ℤ) + 1) (by omega)] at hIH
        exact hIH
    have hfinal : ∑ v with AttainsLvl val π src dst f m v, ordArea src dst r f v =
        ∑ v with AttainsLvl val π src dst f m v ∧ Touched val π src dst f v,
          ordArea src dst r f v +
        ∑ v with AttainsLvl val π src dst f m v ∧ ¬ Touched val π src dst f v,
          ordArea src dst r f v := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun v =>
        AttainsLvl val π src dst f m v) (fun v => Touched val π src dst f v)]
      simp only [Finset.filter_filter]
    rw [hfinal]
    exact (lvl val π (m + 1)).add_mem hpart1 hpart2

end Main

section General

variable [Fintype E] [DecidableEq V] {src dst : E → V}

theorem IsDiscreteAt.zpow_mul_zpow_mul_mem_lvl_iff (h : IsDiscreteAt val π) {j n k : ℤ} {x : K}
    (hk : k = n + 2 * j) : π ^ j * π ^ j * x ∈ lvl val π k ↔ x ∈ lvl val π n := by
  rw [← zpow_add₀ h.ne_zero, hk, show n + 2 * j = n + (j + j) by ring]
  exact h.zpow_mul_mem_lvl_iff

/-- Every vector of `K²` lies in `π ^ n 𝒪²` for some integer `n`. -/
theorem IsDiscreteAt.exists_lvlVec (h : IsDiscreteAt val π) (w : K × K) :
    ∃ n : ℤ, LvlVec val π n w := by
  have key : ∀ x : K, ∃ n : ℤ, x ∈ lvl val π n := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0, hx ▸ (lvl val π 0).zero_mem⟩
    · obtain ⟨n, hn, -⟩ := h.exists_zpow_mem hx
      exact ⟨n, hn⟩
  obtain ⟨n₁, h₁⟩ := key w.1
  obtain ⟨n₂, h₂⟩ := key w.2
  exact ⟨min n₁ n₂, h.mem_lvl_of_le h₁ (min_le_left _ _), h.mem_lvl_of_le h₂ (min_le_right _ _)⟩

open scoped Classical in
/-- **The cancellation theorem for flows on arbitrary finite multigraphs.** Let `val` be a
discrete valuation on `K` with uniformiser `π` and `val 2 < 1`, and let `f` be a `K²`-valued flow
on a finite multigraph such that `ω(f d, f d') ∈ π ^ m 𝒪` for all pairs of darts `d`, `d'` with a
common source. Then the ordered areas of the vertices having a pair of darts with
`ω(f d, f d') ∉ π ^ (m + 1) 𝒪` sum to an element of `π ^ (m + 1) 𝒪`. -/
theorem sum_ordArea_mem_lvl [Fintype V] (h : IsDiscreteAt val π) (h2 : (2 : K) ∈ lvl val π 1)
    (r : E × Bool → ℕ) (hr : Function.Injective r) (m : ℤ) (f : E × Bool → K × K)
    (hf : IsFlow src dst f)
    (hyp : ∀ v, ∀ d ∈ dartsAt src dst v, ∀ d' ∈ dartsAt src dst v,
      areaForm (f d) (f d') ∈ lvl val π m) :
    ∑ v with AttainsLvl val π src dst f m v, ordArea src dst r f v ∈ lvl val π (m + 1) := by
  -- scale the flow by a power of `π` to make it integral
  choose n hn using fun d => h.exists_lvlVec (f d)
  obtain ⟨M, hM⟩ := (Finset.univ.image fun d => -n d).exists_le
  set j : ℤ := max (max M (-m)) 0 with hj
  have hjM : M ≤ j := le_trans (le_max_left _ _) (le_max_left _ _)
  have hjm : -m ≤ j := le_trans (le_max_right _ _) (le_max_left _ _)
  have hj0 : 0 ≤ j := le_max_right _ _
  set f' : E × Bool → K × K := fun d => π ^ j • f d with hf'
  have hint : ∀ d, LvlVec val π 0 (f' d) := by
    intro d
    have h1 : -n d ≤ M := hM _ (Finset.mem_image_of_mem _ (Finset.mem_univ d))
    exact h.lvlVec_of_le (h.lvlVec_smul (k := j + n d) (zpow_mem_lvl j) (hn d) rfl) (by omega)
  have harea : ∀ d d', areaForm (f' d) (f' d') = π ^ j * π ^ j * areaForm (f d) (f d') :=
    fun d d' => by simp only [hf', areaForm_smul_left, areaForm_smul_right]; ring
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = m + 2 * j := ⟨(m + 2 * j).toNat, by omega⟩
  have hyp' : ∀ v, ∀ d ∈ dartsAt src dst v, ∀ d' ∈ dartsAt src dst v,
      areaForm (f' d) (f' d') ∈ lvl val π N := by
    intro v d hd d' hd'
    rw [harea, h.zpow_mul_zpow_mul_mem_lvl_iff hN]
    exact hyp v d hd d' hd'
  have key := sum_ordArea_mem_lvl_of_integral h h2 r hr N f' (isFlow_smul hf _) hint hyp'
  have hset : ∀ v, AttainsLvl val π src dst f' (N : ℤ) v ↔ AttainsLvl val π src dst f m v := by
    intro v
    unfold AttainsLvl
    refine exists_congr fun d => and_congr_right fun _ => exists_congr fun d' =>
      and_congr_right fun _ => not_congr ?_
    rw [harea]
    exact h.zpow_mul_zpow_mul_mem_lvl_iff (n := m + 1) (by omega)
  have hsum : ∑ v with AttainsLvl val π src dst f' (N : ℤ) v, ordArea src dst r f' v =
      π ^ j * π ^ j * ∑ v with AttainsLvl val π src dst f m v, ordArea src dst r f v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr (Finset.filter_congr fun v _ => hset v) fun v _ => ?_
    rw [hf', ordArea_smul]
  rw [hsum, h.zpow_mul_zpow_mul_mem_lvl_iff (n := m + 1) (by omega)] at key
  exact key

end General

end SteinEquidissection

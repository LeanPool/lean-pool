/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.CSContinuous.Continuous
public import LeanPool.Dart.Proofs.Injectivity.OrthogonalFinite
public import LeanPool.Dart.Proofs.ChainConditions.LocalIdempotents
public import LeanPool.Dart.Proofs.Annihilators.Rickart
public import LeanPool.Dart.Proofs.RingProperties.P83.Def
public import LeanPool.Dart.Proofs.Injectivity.IkedaNakayama

/-!
# Nicholson–Yousif, Theorem 4.27: quasi-continuous + I-finite + co-Hopfian ⟹ semiperfect

Nicholson–Yousif, *Quasi-Frobenius Rings*, Cambridge Tracts 158 (2003), **Theorem 4.27**,
(4) ⟹ (1): *a right quasi-continuous, I-finite ring in which monomorphisms `R_R → R_R` are epic
is a semiperfect, right continuous ring.*

Everything here is **left-handed**, following the repo convention: `S` is *left* quasi-continuous
(`IsAnnSplitRing S`, which is what DART's `PROP_000106` on the left delivers, N&Y Theorem 6.31),
I-finite (`OrthogonallyFinite S`), and monomorphisms `_S S → _S S` are epic, i.e.
`P83.left S : ∀ x, l(x) = 0 → IsUnit x`.  The conclusion is that `S` is semiperfect and
`J(S) ⊆ Z(_S S)` — the two facts N&Y's applications actually consume (their `J = Z_r`; the reverse
inclusion is automatic in a semiperfect ring, and the C2 half of continuity, N&Y Lemma 4.25, is
never used downstream).

The route, mirroring N&Y p. 93:

* `not_disjoint_of_isPrimitiveIdempotent` — `S e` is **uniform** for a primitive idempotent `e`
  (indecomposable + CS).  Proved directly from N&Y Theorem 6.31 (4) ⟹ (1), i.e.
  `exists_isIdempotentElem_of_maximal_disjoint`, with no "summand of a CS module is CS" detour:
  the idempotent `g` produced by the complement pair has `g e` an idempotent of the corner `eSe`,
  and primitivity kills it or makes it `e`.
* `isLocalIdempotent_of_isPrimitiveIdempotent_of_p83` — **N&Y Lemma 4.26**: for `a` in the corner
  `eSe`, the kernels of right multiplication by `a` and by `e - a` on `Se` meet in `0`, so
  uniformity makes one of them zero; padding with `1 - e` turns that into `l(a + 1 - e) = 0`,
  and the hypothesis makes `a + 1 - e` a unit, which inverts `a` in the corner.
* `exists_mul_eq_of_annSplit_principal` — **N&Y Theorem 1.33 / Mohamed–Müller Proposition 2.10**
  in its principal form: if `w ∈ Se`, `v ∈ S(1 - e)` and `l(w) ⊆ l(v)` then `v ∈ wS`.
* `isSemiperfectRing_and_jacobson_le_singular_of_annSplit` — the theorem itself.
-/

@[expose] public section



universe u

namespace DartLean

namespace QuasiContinuousSemiperfect

open OrthogonalFinite

variable {S : Type u} [Ring S]

/-! ### `Se` is uniform for a primitive idempotent `e` -/

/-- **A primitive idempotent of a left quasi-continuous ring generates a uniform left ideal.**

If `X, Y ≤ Se` are nonzero and disjoint, then `X` is disjoint from `Y ⊕ S(1 - e)`; a complement
pair `(C, D)` with `X ≤ C` and `Y ⊕ S(1-e) ≤ D` is `(Sg, S(1-g))` for an idempotent `g`
(N&Y Theorem 6.31 (4) ⟹ (1)).  From `S(1-e) ≤ S(1-g)` one gets `e g = g`, so `f := g e` is an
idempotent of the corner `eSe`; primitivity gives `f = 0` — which forces `X = 0`, since
`x ∈ X` has `x = x g` and `x = x e`, so `x = x g e = x f` — or `f = e`, which forces `Y = 0` in
the same way from `y g = 0`. -/
theorem not_disjoint_of_isPrimitiveIdempotent (h : IsAnnSplitRing S) {e : S}
    (he : TauCeti.IsPrimitiveIdempotent e) {X Y : Ideal S}
    (hX : X ≤ Ideal.span {e}) (hY : Y ≤ Ideal.span {e}) (hX0 : X ≠ ⊥) (hY0 : Y ≠ ⊥) :
    ¬ Disjoint X Y := by
  intro hdisj
  have hei : IsIdempotentElem e := he.isIdempotentElem
  have hmem : ∀ x : S, x ∈ (Ideal.span {e} : Ideal S) ↔ x * e = x :=
    fun x => TauCeti.mem_span_singleton_iff_mul_eq_self hei
  have hmem' : ∀ x : S, x ∈ (Ideal.span {(1 : S) - e} : Ideal S) ↔ x * ((1 : S) - e) = x :=
    fun x => TauCeti.mem_span_singleton_iff_mul_eq_self (hei.one_sub)
  -- `X` is disjoint from `Y ⊔ S(1 - e)`.
  have hdisj2 : Disjoint X (Y ⊔ Ideal.span {(1 : S) - e}) := by
    rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro z ⟨hzX, hzYE⟩
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hzYE
    have hze : (y + w) * e = y + w := (hmem _).mp (hX hzX)
    have hye : y * e = y := (hmem _).mp (hY hy)
    have hwe : w * e = 0 := by
      have hw' := (hmem' w).mp hw
      rw [mul_sub, mul_one, sub_eq_self] at hw'
      exact hw'
    have hzy : y + w = y := by
      rw [← hze, add_mul, hye, hwe, add_zero]
    have hzX' : y ∈ X := hzy ▸ hzX
    have hy0 : y = 0 := hdisj.le_bot ⟨hzX', hy⟩
    rw [hzy, hy0]
  -- Complement pair `(C, D)` with `X ≤ C`, `Y ⊔ S(1-e) ≤ D`.
  obtain ⟨D, hYD, hDmax⟩ :=
    exists_maximal_disjoint_of_le (a := Y ⊔ Ideal.span {(1 : S) - e}) (b := X) hdisj2
  obtain ⟨C, hXC, hCmax⟩ :=
    exists_maximal_disjoint_of_le (a := X) (b := D) hDmax.1.symm
  have hDmax' : Maximal (fun Z : Ideal S => Disjoint C Z) D := by
    refine ⟨hCmax.1.symm, fun D' hD' hDD' => ?_⟩
    exact hDmax.2 (hD'.mono_left hXC) hDD'
  obtain ⟨g, hg, hCg, hDg⟩ := exists_isIdempotentElem_of_maximal_disjoint h hDmax' hCmax
  -- `S(1 - e) ≤ S(1 - g)` gives `e g = g`, so `f = g e` is an idempotent of `e S e`.
  have h1eD : (1 : S) - e ∈ D := hYD (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
  have h1eg : ((1 : S) - e) * ((1 : S) - g) = (1 : S) - e := by
    rw [hDg] at h1eD
    exact TauCeti.mem_span_singleton_iff_mul_eq_self hg.one_sub |>.mp h1eD
  have heg : e * g = g := by
    have : ((1 : S) - e) * g = 0 := by
      have := h1eg
      rw [mul_sub, mul_one, sub_eq_self] at this
      exact this
    rw [sub_mul, one_mul, sub_eq_zero] at this
    exact this.symm
  set f : S := g * e with hf
  have hfi : IsIdempotentElem f := by
    change g * e * (g * e) = g * e
    calc g * e * (g * e) = g * (e * g) * e := by noncomm_ring
      _ = g * g * e := by rw [heg]
      _ = g * e := by rw [hg.eq]
  have hef : e * f = f := by rw [hf, ← mul_assoc, heg]
  have hfe : f * e = f := by rw [hf, mul_assoc, hei.eq]
  rcases he.eq_zero_or_eq hfi hef hfe with h0 | h0
  · -- `f = 0` kills `X`.
    refine hX0 (Submodule.eq_bot_iff _ |>.mpr fun x hx => ?_)
    have hxg : x * g = x := by
      rw [hCg] at hXC
      exact TauCeti.mem_span_singleton_iff_mul_eq_self hg |>.mp (hXC hx)
    have hxe : x * e = x := (hmem x).mp (hX hx)
    calc x = x * e := hxe.symm
      _ = x * g * e := by rw [hxg]
      _ = x * f := by rw [hf, mul_assoc]
      _ = 0 := by rw [h0, mul_zero]
  · -- `f = e` kills `Y`.
    refine hY0 (Submodule.eq_bot_iff _ |>.mpr fun y hy => ?_)
    have hyD : y ∈ D := hYD (Submodule.mem_sup_left hy)
    have hyg : y * g = 0 := by
      rw [hDg] at hyD
      have := TauCeti.mem_span_singleton_iff_mul_eq_self hg.one_sub |>.mp hyD
      rw [mul_sub, mul_one, sub_eq_self] at this
      exact this
    have hye : y * e = y := (hmem y).mp (hY hy)
    calc y = y * e := hye.symm
      _ = y * f := by rw [h0]
      _ = y * g * e := by rw [hf, mul_assoc]
      _ = 0 := by rw [hyg, zero_mul]

/-! ### Local idempotents (N&Y Lemma 4.26) -/

/-- **Padding with `1 - e`.**  If right multiplication by an element `a` of the corner `eSe` is
injective on `Se`, then `l(a + 1 - e) = 0`, so `a + 1 - e` is a unit by the hypothesis that
monomorphisms `_S S → _S S` are epic, and `b = e u⁻¹ e` is a left inverse of `a` in the corner
(because `u e = a`). -/
theorem exists_corner_leftInv_of_p83 (hco : P83.left S) {e a : S} (hei : IsIdempotentElem e)
    (hea : e * a = a) (hae : a * e = a)
    (hker : (Ideal.span {e} : Ideal S) ⊓ leftAnnihilator {a} = ⊥) :
    ∃ b : S, e * b = b ∧ b * e = b ∧ b * a = e := by
  have hcompl : IsCompl (Ideal.span {e} : Ideal S) (Ideal.span {(1 : S) - e}) :=
    isCompl_span_singleton_idempotent hei
  set u : S := a + 1 - e with hu
  have hue : u * e = a := by
    rw [hu, sub_mul, add_mul, one_mul, hae, hei.eq]
    abel
  have hlu : ∀ z : S, z * u = 0 → z = 0 := by
    intro z hz
    have hsplit : z * u = z * e * a + z * ((1 : S) - e) := by
      rw [hu]
      calc z * (a + 1 - e) = z * a + z * ((1 : S) - e) := by noncomm_ring
        _ = z * e * a + z * ((1 : S) - e) := by rw [mul_assoc, hea]
    have hmem1 : z * e * a ∈ (Ideal.span {e} : Ideal S) :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mpr (by rw [mul_assoc, hae])
    have hmem2 : z * ((1 : S) - e) ∈ (Ideal.span {(1 : S) - e} : Ideal S) :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self hei.one_sub).mpr
        (by rw [mul_assoc, hei.one_sub.eq])
    have hzero : z * e * a = 0 ∧ z * ((1 : S) - e) = 0 := by
      have heq : z * e * a = -(z * ((1 : S) - e)) := by
        rw [eq_neg_iff_add_eq_zero, ← hsplit]; exact hz
      have h1 : z * e * a ∈ (Ideal.span {e} : Ideal S) ⊓ Ideal.span {(1 : S) - e} :=
        ⟨hmem1, heq ▸ Submodule.neg_mem _ hmem2⟩
      have h1' : z * e * a = 0 := by
        simpa using hcompl.disjoint.le_bot h1
      exact ⟨h1', by rw [← neg_eq_zero, ← heq, h1']⟩
    have hze : z * e = z := by
      have := hzero.2
      rw [mul_sub, mul_one, sub_eq_zero] at this
      exact this.symm
    have hmemK : z ∈ (Ideal.span {e} : Ideal S) ⊓ leftAnnihilator {a} := by
      refine ⟨(TauCeti.mem_span_singleton_iff_mul_eq_self hei).mpr hze, ?_⟩
      refine mem_leftAnnihilator_singleton.mpr ?_
      calc z * a = z * e * a := by rw [hze]
        _ = 0 := hzero.1
    simpa [hker] using hmemK
  obtain ⟨v, hv⟩ := (hco u hlu).exists_right_inv
  obtain ⟨v', hv'⟩ := (hco u hlu).exists_left_inv
  have hvv : v = v' := by
    calc v = 1 * v := (one_mul v).symm
      _ = v' * u * v := by rw [hv']
      _ = v' * (u * v) := by noncomm_ring
      _ = v' := by rw [hv, mul_one]
  refine ⟨e * v * e, ?_, ?_, ?_⟩
  · calc e * (e * v * e) = e * e * v * e := by noncomm_ring
      _ = e * v * e := by rw [hei.eq]
  · calc e * v * e * e = e * v * (e * e) := by noncomm_ring
      _ = e * v * e := by rw [hei.eq]
  calc e * v * e * a = e * v * (e * a) := by noncomm_ring
    _ = e * v * a := by rw [hea]
    _ = e * v * (u * e) := by rw [hue]
    _ = e * (v * u) * e := by noncomm_ring
    _ = e * e := by rw [hvv, hv', mul_one]
    _ = e := hei.eq

/-- **Nicholson–Yousif, Lemma 4.26** for `M = _S S`: in a left quasi-continuous ring in which
monomorphisms `_S S → _S S` are epic, every primitive idempotent is **local**.

For `a` in the corner `eSe`, the two kernels `Se ⊓ l(a)` and `Se ⊓ l(e - a)` meet in `0`
(`z e = z`, `z a = 0` and `z(e - a) = 0` give `z = z e = 0`), so uniformity of `Se`
(`not_disjoint_of_isPrimitiveIdempotent`) makes one of them zero and
`exists_corner_leftInv_of_p83` inverts the corresponding element in the corner. -/
theorem isLocalIdempotent_of_isPrimitiveIdempotent_of_p83 (h : IsAnnSplitRing S)
    (hco : P83.left S) {e : S} (he : TauCeti.IsPrimitiveIdempotent e) : IsLocalIdempotent e := by
  have hei := he.isIdempotentElem
  refine isLocalIdempotent_of_leftInv_dichotomy hei he.ne_zero ?_
  intro a hea hae
  have hea' : e * (e - a) = e - a := by rw [mul_sub, hei.eq, hea]
  have hae' : (e - a) * e = e - a := by rw [sub_mul, hei.eq, hae]
  have hdisj : Disjoint ((Ideal.span {e} : Ideal S) ⊓ leftAnnihilator {a})
      ((Ideal.span {e} : Ideal S) ⊓ leftAnnihilator {e - a}) := by
    rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro z ⟨⟨hz1, hz2⟩, ⟨-, hz3⟩⟩
    have hze : z * e = z := (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp hz1
    have h2 : z * a = 0 := mem_leftAnnihilator_singleton.mp hz2
    have h3 : z * (e - a) = 0 := mem_leftAnnihilator_singleton.mp hz3
    rw [mul_sub, h2, sub_zero, hze] at h3
    exact h3
  have hcases : (Ideal.span {e} : Ideal S) ⊓ leftAnnihilator {a} = ⊥ ∨
      (Ideal.span {e} : Ideal S) ⊓ leftAnnihilator {e - a} = ⊥ := by
    by_contra hc
    push Not at hc
    exact not_disjoint_of_isPrimitiveIdempotent h he inf_le_left inf_le_left hc.1 hc.2 hdisj
  rcases hcases with hk | hk
  · exact Or.inl (exists_corner_leftInv_of_p83 hco hei hea hae hk)
  · exact Or.inr (exists_corner_leftInv_of_p83 hco hei hea' hae' hk)

/-! ### Relative injectivity in principal form (N&Y Theorem 1.33) -/

/-- **Mohamed–Müller Proposition 2.10 / N&Y Theorem 1.33, principal form.**  In a left
quasi-continuous ring, if `w ∈ Se`, `v ∈ S(1 - e)` and `l(w) ⊆ l(v)`, then `v ∈ w S`.

(The general statement — `S(1-e)` is `Se`-injective — is
`IkedaNakayama.exists_mul_eq_of_annSplit`; this is the same argument run on the principal left
ideal `S(w - v)`, which avoids having to manufacture the linear map `Sw → S(1-e)`.) -/
theorem exists_mul_eq_of_annSplit_principal (h : IsAnnSplitRing S) {e : S}
    (hei : IsIdempotentElem e) {w v : S} (hwe : w * e = w) (hve : v * e = 0)
    (hann : ∀ s : S, s * w = 0 → s * v = 0) : ∃ c : S, v = w * c := by
  set M₂ : Ideal S := Ideal.span {(1 : S) - e} with hM₂
  set B : Ideal S := Ideal.span {w - v} with hB
  have hvM₂ : v ∈ M₂ := (TauCeti.mem_span_singleton_iff_mul_eq_self hei.one_sub).mpr
    (by rw [mul_sub, mul_one, hve, sub_zero])
  have hdisj : Disjoint M₂ B := by
    rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro z ⟨hz₂, hzB⟩
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hzB
    have hze : z * e = 0 := by
      have := (TauCeti.mem_span_singleton_iff_mul_eq_self hei.one_sub).mp hz₂
      rw [mul_sub, mul_one, sub_eq_self] at this
      exact this
    have hsw : s * w = 0 := by
      have : s * (w - v) * e = 0 := by rw [hs]; exact hze
      calc s * w = s * (w - v) * e := by rw [mul_sub, sub_mul, mul_assoc, mul_assoc, hwe, hve,
                                              mul_zero, sub_zero]
        _ = 0 := this
    have hsv : s * v = 0 := hann s hsw
    rw [← hs, mul_sub, hsw, hsv, sub_zero]
  obtain ⟨D, hBD, hDmax⟩ := exists_maximal_disjoint_of_le (a := B) (b := M₂) hdisj
  have hcompl : IsCompl M₂ (Ideal.span {e}) := (isCompl_span_singleton_idempotent hei).symm
  obtain ⟨g, hg, hM₂g, hDg⟩ := exists_isIdempotentElem_of_maximal_disjoint h hDmax
    (IkedaNakayama.maximal_disjoint_symm hcompl hDmax)
  have hwvD : w - v ∈ D := hBD (Ideal.mem_span_singleton_self _)
  have hwvg : (w - v) * g = 0 := by
    rw [hDg] at hwvD
    have := (TauCeti.mem_span_singleton_iff_mul_eq_self hg.one_sub).mp hwvD
    rw [mul_sub, mul_one, sub_eq_self] at this
    exact this
  have hvg : v * g = v := by
    rw [hM₂g] at hvM₂
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self hg).mp hvM₂
  refine ⟨g, ?_⟩
  rw [sub_mul, sub_eq_zero] at hwvg
  rw [← hvg, ← hwvg]

/-! ### Essentiality from the uniform decomposition -/

/-- In a pairwise orthogonal list, any two entries are equal or orthogonal. -/
theorem eq_or_orthogonal_of_pairwise : ∀ {l : List S},
    l.Pairwise (fun a b => a * b = 0 ∧ b * a = 0) →
    ∀ x ∈ l, ∀ y ∈ l, x = y ∨ (x * y = 0 ∧ y * x = 0)
  | [], _, _, hx, _, _ => absurd hx (List.not_mem_nil)
  | a :: t, hpw, x, hx, y, hy => by
      have hcons := List.pairwise_cons.mp hpw
      rcases List.mem_cons.mp hx with rfl | hx'
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact Or.inl rfl
        · exact Or.inr (hcons.1 y hy')
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact Or.inr ⟨(hcons.1 x hx').2, (hcons.1 x hx').1⟩
        · exact eq_or_orthogonal_of_pairwise hcons.2 x hx' y hy'

/-- **A left ideal meeting every uniform summand is essential in the sum.**  Along a pairwise
orthogonal list of primitive idempotents, `⨁ (T ⊓ S eᵢ)` is essential in `⨁ S eᵢ` as soon as
every `T ⊓ S eᵢ` is nonzero, because each `S eᵢ` is uniform. -/
theorem exists_le_isEssentialIn_spanSup (h : IsAnnSplitRing S) :
    ∀ {l : List S}, (∀ x ∈ l, TauCeti.IsPrimitiveIdempotent x) →
      l.Pairwise (fun a b => a * b = 0 ∧ b * a = 0) →
      ∀ T : Ideal S, (∀ x ∈ l, T ⊓ Ideal.span {x} ≠ ⊥) →
      ∃ K : Ideal S, K ≤ T ∧ IsEssentialIn K (spanSup l)
  | [], _, _, T, _ => ⟨⊥, bot_le, ⟨le_rfl, fun K hK hK0 => absurd (le_bot_iff.mp hK) hK0⟩⟩
  | a :: t, hprim, hpw, T, hT => by
      have hcons := List.pairwise_cons.mp hpw
      have hpa : TauCeti.IsPrimitiveIdempotent a := hprim a List.mem_cons_self
      obtain ⟨K, hKT, hKess⟩ := exists_le_isEssentialIn_spanSup h
        (fun x hx => hprim x (List.mem_cons_of_mem _ hx)) hcons.2 T
        (fun x hx => hT x (List.mem_cons_of_mem _ hx))
      have hdisj : Disjoint (Ideal.span {a} : Submodule S S) (spanSup t) :=
        disjoint_span_spanSup hpa.isIdempotentElem fun b hb => (hcons.1 b hb).2
      have hess1 : IsEssentialIn (T ⊓ Ideal.span {a}) (Ideal.span {a}) := by
        refine ⟨inf_le_right, fun Kx hKx hKx0 hcon => ?_⟩
        refine not_disjoint_of_isPrimitiveIdempotent h hpa inf_le_right hKx
          (hT a List.mem_cons_self) hKx0 ?_
        rw [disjoint_iff]
        exact hcon
      refine ⟨(T ⊓ Ideal.span {a}) ⊔ K, sup_le inf_le_left hKT, ?_⟩
      rw [spanSup_cons]
      exact hess1.sup_disjoint hKess hdisj

/-! ### N&Y Theorem 4.27, (4) ⟹ (1) -/

/-- **Nicholson–Yousif, Theorem 4.27, (4) ⟹ (1)** (left-handed): a **left quasi-continuous**,
**I-finite** ring in which **monomorphisms `_S S → _S S` are epic** is **semiperfect**, and its
Jacobson radical is contained in the left singular ideal (`J ⊆ Z(_S S)`, one half of Utumi's
`J = Z_l`; the other half holds in every semiperfect ring).

Proof, mirroring N&Y p. 93.  Orthogonal finiteness splits `1 = e₁ + ⋯ + eₙ` into primitive
orthogonal idempotents (`exists_splitsIntoPrimitives_one`), each `S eᵢ` is uniform
(`not_disjoint_of_isPrimitiveIdempotent`) hence each `eᵢ` is local
(`isLocalIdempotent_of_isPrimitiveIdempotent_of_p83`, N&Y Lemma 4.26), and Anderson–Fuller 27.6
(`isSemiperfectRing_of_sum_local`) gives semiperfectness.

For `J ⊆ Z_l` it is enough that `l(a eᵢ) ⊓ S eⱼ ≠ 0` for all `i, j`, since the `S eⱼ` are uniform
and sum to `S` (`exists_le_isEssentialIn_spanSup`) and `a = ∑ᵢ a eᵢ`.  If `l(a e) ⊓ S e = 0` for
`e = eᵢ = eⱼ`, then right multiplication by the corner element `e a e` is injective on `S e`, so
`exists_corner_leftInv_of_p83` inverts it: `c (e a e) = e` with `e a e ∈ J`, whence `e = 0`.  If
`e = eᵢ ≠ eⱼ = x` then `l(x a e) ⊆ l(x)` (an `s` with `s x a e = 0` has `s x ∈ l(a e) ⊓ S x = 0`),
so `exists_mul_eq_of_annSplit_principal` gives `x = x a e d`, again forcing `x = 0`. -/
theorem isSemiperfectRing_and_jacobson_le_singular (h : IsAnnSplitRing S)
    (hfin : OrthogonallyFinite S) (hco : P83.left S) :
    IsSemiperfectRing S ∧ IsSemipotentRing S ∧
      ∀ a ∈ Ring.jacobson S, IsEssential (leftAnnihilator {a}) := by
  obtain ⟨l, hprim, hpw, -, hsum⟩ := exists_splitsIntoPrimitives_one hfin
  have hloc : ∀ x ∈ l, IsLocalIdempotent x := fun x hx =>
    isLocalIdempotent_of_isPrimitiveIdempotent_of_p83 h hco (hprim x hx)
  have htop : spanSup l = ⊤ := by
    have hone : (1 : S) ∈ spanSup l := hsum ▸ sum_mem_spanSup l
    rw [eq_top_iff]
    intro x _
    simpa using (spanSup l).smul_mem x hone
  refine ⟨isSemiperfectRing_of_sum_local (fun x hx => Or.inr (hloc x hx)) hsum,
    isSemipotentRing_of_sum_local (fun x hx => Or.inr (hloc x hx)) hsum, ?_⟩
  -- Every `a e` with `e` in the family is singular.
  have hkey : ∀ a ∈ Ring.jacobson S, ∀ b ∈ l, a * b ∈ singularSubmodule S S := by
    intro a ha b hb
    have hpb : TauCeti.IsPrimitiveIdempotent b := hprim b hb
    have hib : IsIdempotentElem b := hpb.isIdempotentElem
    have hT : ∀ x ∈ l, leftAnnihilator {a * b} ⊓ Ideal.span {x} ≠ ⊥ := by
      intro x hx hbot
      rcases eq_or_orthogonal_of_pairwise hpw x hx b hb with rfl | ⟨hxb, hbx⟩
      · -- the diagonal case: right multiplication by `x a x` is injective on `S x`
        have hk : (Ideal.span {x} : Ideal S) ⊓ leftAnnihilator {x * a * x} = ⊥ := by
          rw [Submodule.eq_bot_iff]
          rintro z ⟨hz1, hz2⟩
          have hzx : z * x = z := (TauCeti.mem_span_singleton_iff_mul_eq_self hib).mp hz1
          have h2 : z * (x * a * x) = 0 := mem_leftAnnihilator_singleton.mp hz2
          have h3 : z * (a * x) = 0 := by
            calc z * (a * x) = z * x * (a * x) := by rw [hzx]
              _ = z * (x * a * x) := by noncomm_ring
              _ = 0 := h2
          have hmem : z ∈ leftAnnihilator {a * x} ⊓ Ideal.span {x} :=
            ⟨mem_leftAnnihilator_singleton.mpr h3, hz1⟩
          simpa [hbot] using hmem
        obtain ⟨c, -, -, hc⟩ := exists_corner_leftInv_of_p83 hco hib
          (by rw [← mul_assoc, ← mul_assoc, hib.eq]) (by rw [mul_assoc, hib.eq]) hk
        -- `c x a ∈ J` and `(c x a) x = x`, so `(1 - c x a) x = 0` and `x = 0`
        have hjac : c * x * a ∈ Ring.jacobson S := by
          have := Ideal.mul_mem_left (Ring.jacobson S) (c * x) ha
          simpa [mul_assoc] using this
        have hxeq : c * x * a * x = x := by
          calc c * x * a * x = c * (x * a * x) := by simp [mul_assoc]
            _ = x := hc
        have hunit : IsUnit ((1 : S) - c * x * a) := isUnit_one_sub_of_mem_jacobson hjac
        have hzero : ((1 : S) - c * x * a) * x = 0 := by rw [sub_mul, one_mul, hxeq, sub_self]
        obtain ⟨u, hu⟩ := hunit.exists_left_inv
        have : x = 0 := by
          calc x = u * (((1 : S) - c * x * a) * x) := by rw [← mul_assoc, hu, one_mul]
            _ = 0 := by rw [hzero, mul_zero]
        exact hpb.ne_zero this
      · -- the off-diagonal case: relative injectivity
        have hann : ∀ s : S, s * (x * a * b) = 0 → s * x = 0 := by
          intro s hs
          have hmem : s * x ∈ leftAnnihilator {a * b} ⊓ Ideal.span {x} := by
            refine ⟨mem_leftAnnihilator_singleton.mpr ?_, ?_⟩
            · calc s * x * (a * b) = s * (x * a * b) := by noncomm_ring
                _ = 0 := hs
            · exact (TauCeti.mem_span_singleton_iff_mul_eq_self
                (hprim x hx).isIdempotentElem).mpr (by rw [mul_assoc, (hprim x
                  hx).isIdempotentElem.eq])
          simpa [hbot] using hmem
        obtain ⟨d, hd⟩ := exists_mul_eq_of_annSplit_principal h hib
          (w := x * a * b) (v := x) (by rw [mul_assoc, hib.eq]) hxb hann
        have hjac : a * b * d ∈ Ring.jacobson S :=
          Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ ha)
        have hunit : IsUnit ((1 : S) - a * b * d) := isUnit_one_sub_of_mem_jacobson hjac
        have hzero : x * ((1 : S) - a * b * d) = 0 := by
          rw [mul_sub, mul_one]
          rw [sub_eq_zero]
          calc x = x * a * b * d := hd
            _ = x * (a * b * d) := by simp [mul_assoc]
        obtain ⟨u, hu⟩ := hunit.exists_right_inv
        have : x = 0 := by
          calc x = x * ((1 : S) - a * b * d) * u := by rw [mul_assoc, hu, mul_one]
            _ = 0 := by rw [hzero, zero_mul]
        exact (hprim x hx).ne_zero this
    obtain ⟨K, hKT, hKess⟩ := exists_le_isEssentialIn_spanSup h hprim hpw _ hT
    rw [htop] at hKess
    exact mem_singularSubmodule_self.mpr
      (IsEssential.mono hKT (isEssentialIn_top_iff.mp hKess))
  intro a ha
  refine mem_singularSubmodule_self.mp ?_
  have hlist : ∀ t : List S, (∀ x ∈ t, x ∈ l) → a * t.sum ∈ singularSubmodule S S := by
    intro t
    induction t with
    | nil => simp
    | cons b s ih =>
        intro hmem
        rw [List.sum_cons, mul_add]
        exact Submodule.add_mem _ (hkey a ha b (hmem b List.mem_cons_self))
          (ih fun x hx => hmem x (List.mem_cons_of_mem _ hx))
  have := hlist l (fun _ hx => hx)
  rwa [hsum, mul_one] at this

end QuasiContinuousSemiperfect

end DartLean

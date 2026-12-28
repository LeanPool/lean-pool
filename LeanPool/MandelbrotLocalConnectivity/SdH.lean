/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SdE
public import LeanPool.MandelbrotLocalConnectivity.SdG
public import LeanPool.MandelbrotLocalConnectivity.QuadMapC
public import LeanPool.MandelbrotLocalConnectivity.UzD
public import LeanPool.MandelbrotLocalConnectivity.UnifC
public import LeanPool.MandelbrotLocalConnectivity.Schoen
public import LeanPool.MandelbrotLocalConnectivity.ArcFromA
public import LeanPool.MandelbrotLocalConnectivity.NcH

/-!
# The family `S_♭`

`notes-review/AL-blueprint-A.md`, section 3 (c), section 4 (R1), package B2.

* `exists_flat`: for the disk `U` with the flowers `C j`, marked by the plane of the polynomial:
  the marks, the petals, the words, and **a finite family of side classes, at most `(3 (q + 1) ^ 2
  + q ^ 2) p`, that contains all
  nontrivial classes of finite width greater than 2 and all hops, and has a disjoint realization
  in the plane.** No fact is left as a hypothesis.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real ENNReal

namespace MLC.Sd
open MLC.CanonProof MLC.Funnel MLC.Pw MLC.Surf MLC.Nc MLC.CoverFacts

variable {p q : ℕ} [NeZero p] {U : Set ℂ} {C : ZMod p → Set ℂ} {P : ZMod p → ℂ → ℂ}
  {h : ZMod p → ℝ} {x : ZMod p → ℤ → ℝ}

theorem riemannMapping : Ident.RiemannMapping := Unif.riemannMapping Uz.planeUnif schoenflies

theorem ends_of (H : Holes U C)
    (hA : ∀ i, Height.AnnularCover U (⋃ i, C i) (C i) (h i) (P i)) :
    Ends (U \ ⋃ i, C i) (fun i => 𝓝ˢ (C i)) P h :=
  by
  obtain ⟨h₀, P₀, O⟩ := outerCoverExists Uz.planeUnif riemannMapping U p C H
  have Sy := sys H (extRiemann riemannMapping) hA O
  exact
    ⟨fun e => Sy.af (some e), fun e f hef =>
      Sy.disj (some e) (some f) fun h => hef (Option.some.inj h)⟩

theorem ac_of (H : Holes U C) (hA : ∀ i, Height.AnnularCover U (⋃ i, C i) (C i) (h i) (P i))
    (e : ZMod p) : AC (C e) (U \ ⋃ i, C i) (P e) (h e) :=
  by
  obtain ⟨hm, -⟩ := (hA e).cover
  refine
    FunnelFacts.AC_of (hA e) H.isOpen
      ⟨⟨_, hm (x := (h e / 2 * I : ℂ)) ?_⟩, H.preconn (extRiemann riemannMapping)⟩
  have := (hA e).pos
  constructor <;> simp <;> linarith

/-- the marks at all ends; the marks at the outer end are not used -/
noncomputable def allx (q : ℕ) (x : ZMod p → ℤ → ℝ) (e : Option (ZMod p)) : ℤ → ℝ :=
  e.elim (fun n => n / q) x

omit [NeZero p] in
lemma allx_marks (X : Marks q x) : Marks q (allx q x) := by
  have hq : 0 < (q : ℝ) := by have := X.two_le; exact_mod_cast (by omega : 0 < q)
  refine ⟨X.two_le, ?_, ?_⟩
  · rintro (_ | e)
    · intro n n' hn
      exact div_lt_div_of_pos_right (by exact_mod_cast hn) hq
    · exact X.mono e
  · rintro (_ | e) n
    · change ((n + q : ℤ) : ℝ) / q = n / q + 1
      push_cast; field_simp
    · exact X.per e n

/-- **The number of side classes.** -/
theorem card_le (H : Holes U C)
    (hA : ∀ i, Height.AnnularCover U (⋃ i, C i) (C i) (h i) (P i)) (X : Marks q x) {m : ℕ}
    {b : Fin m → SC P h x} (hb : ∀ i, ¬(b i).Trv q) (hr : ∀ i j, i ≠ j → ¬(b i).Rel q (b j))
    {W : Fin m → ℝ} {Φ Ψ : Fin m → ℂ → ℂ} (R : ∀ i, (b i).Rc (W i) (Φ i) (Ψ i))
    (hW : ∀ i, 2 < W i) : m ≤ (3 * (q + 1) ^ 2 + q ^ 2) * p :=
  by
  obtain ⟨h₀, P₀, O⟩ := outerCoverExists Uz.planeUnif riemannMapping U p C H
  have hR := extRiemann riemannMapping
  have Sy := sys H hR hA O
  have X' : Marks q (allx q x) := allx_marks X
  let b' : Fin m → SC (allP P P₀) (allh h h₀) (allx q x) := fun i =>
    ⟨some (b i).e, some (b i).f, (b i).T, (b i).T', (b i).L, (b i).k, (b i).k', (b i).s,
      (b i).t, (b i).u, (b i).v, (b i).hst, (b i).huv, (b i).hI, (b i).hJ⟩
  have h1 :=
    card_le' Sy QuadMap.quadMap X' (Finset.univ.image some) (M := 3 * p)
      (fun n A hA' hA2 =>
        by
        have h2 :=
          count
            (ArcFrom.arcCount Sf.arcBound_all ArcCnt.punctRank
              (PlaneRest.collapseFact riemannMapping (Cara.caratheodory schoenflies)))
            H hR hA O Sy hA' (fun k => (exists_rec Sy QuadMap.quadMap (A k)).some)
            Finset.univ fun k _ =>
            by
            refine ⟨by rw [← Rec.wid]; exact (hA2 k).1, ?_, ?_⟩
            · obtain ⟨e, -, he⟩ := Finset.mem_image.1 (hA2 k).2.1; rw [← he];
              exact Option.some_ne_none e
            · obtain ⟨e, -, he⟩ := Finset.mem_image.1 (hA2 k).2.2; rw [← he];
              exact Option.some_ne_none e
        simpa using h2)
      (b := b')
      (fun i =>
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
      (fun i t => hb i ⟨Option.some.inj t.1, t.2⟩)
      (fun i j hij r =>
        hr i j hij
          (by
            obtain ⟨Θ, Θ', L, ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩⟩ := r
            · exact ⟨Θ, Θ', L, .inl ⟨Option.some.inj r1, Option.some.inj r2, r3⟩⟩
            · exact ⟨Θ, Θ', L, .inr ⟨Option.some.inj r1, Option.some.inj r2, r3⟩⟩))
      (W := W) (Φ := Φ) (Ψ := Ψ) R hW
  rw [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_univ,
    ZMod.card] at h1
  calc
    m ≤ _ := h1
    _ = _ := by ring

/-- the classes that are counted -/
def SC.Big (q : ℕ) (b : SC P h x) : Prop := ¬ b.Trv q ∧ ∃ W Φ Ψ, b.Rc W Φ Ψ ∧ 2 < W

/-- **A finite family of all big classes.** -/
theorem exists_max (H : Holes U C)
    (hA : ∀ i, Height.AnnularCover U (⋃ i, C i) (C i) (h i) (P i)) (X : Marks q x) :
    ∃ (m : ℕ) (b : Fin m → SC P h x),
      m ≤ (3 * (q + 1) ^ 2 + q ^ 2) * p ∧
        (∀ i, (b i).Big q) ∧
          (∀ i j, i ≠ j → ¬(b i).Rel q (b j)) ∧
            ∀ b' : SC P h x, b'.Big q → ∃ i, (b i).Rel q b' :=
  by
  classical
  let Q : ℕ → Prop := fun m =>
    ∃ b : Fin m → SC P h x, (∀ i, (b i).Big q) ∧ ∀ i j, i ≠ j → ¬(b i).Rel q (b j)
  have hQ : ∀ m, Q m → m ≤ (3 * (q + 1) ^ 2 + q ^ 2) * p := fun m ⟨b, h1, h2⟩ =>
    by
    choose h3 W Φ Ψ h4 h5 using h1
    exact card_le H hA X h3 h2 h4 h5
  have h0 : Q 0 := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨b, h1, h2⟩ := Nat.findGreatest_spec (P := Q) (Nat.zero_le _) h0
  refine ⟨_, b, hQ _ ⟨b, h1, h2⟩, h1, h2, fun b' hb' => ?_⟩
  by_contra! h3
  have h4 : Q (Nat.findGreatest Q ((3 * (q + 1) ^ 2 + q ^ 2) * p) + 1) :=
    by
    refine ⟨Fin.cons b' b, fun i => ?_, fun i j => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hb'
      · simpa using h1 i
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · exact fun h => absurd rfl h
      · intro _ r; exact h3 j (by simpa using r.symm)
      · intro _ r; exact h3 i (by simpa using r)
      · intro hij r; exact h2 i j (fun h => hij (by rw [h])) (by simpa using r)
  have := Nat.le_findGreatest (hQ _ h4) h4
  omega

omit [NeZero p] in
/-- the hop from the side `k` to the side `k + 1` -/
theorem hop_big (hp : ∀ e, 0 < h e) (X : Marks q x) (e : ZMod p) (k : ℤ) :
    ∃ b : SC P h x, b.Big q ∧ b.e = e ∧ b.f = e ∧ b.T = id ∧ b.k = k ∧ b.k' = k + 1 :=
  by
  obtain ⟨ε, h1, h2, h3, W, Φ, Ψ, R, hW⟩ :=
    exists_hop QuadMap.quadMap (hp e) (X.mono e (lt_add_one k))
      (X.mono e (lt_add_one (k + 1)))
  have L : Lift (P e) (P e) (h e) (h e) id id :=
    ⟨differentiableOn_id, mapsTo_id _, differentiableOn_id, mapsTo_id _, fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl⟩
  refine
    ⟨⟨e, e, id, id, L, k, k + 1, x e k, x e (k + 1) - ε, x e (k + 1) + ε, x e (k + 1 + 1),
        h2, h3, Ioo_subset_Ioo_right (by linarith), Ioo_subset_Ioo_left (by linarith)⟩,
      ⟨?_, W, Φ, Ψ, R, hW⟩, rfl, rfl, rfl, rfl, rfl⟩
  rintro ⟨-, n, h4, h5⟩
  have hz : (h e / 2 * I : ℂ) ∈ S (h e) := by have := hp e; constructor <;> simp <;> linarith
  have h6 : (n : ℂ) = 0 := by have := h4 _ hz; simpa using this
  have h7 : n = 0 := by exact_mod_cast h6
  rw [h7] at h5; simp at h5

omit [NeZero p] in
/-- a class with full sides and finite width greater than 2 is big -/
theorem full_big (hp : ∀ e, 0 < h e) (X : Marks q x) {e f : ZMod p} {T T' : ℂ → ℂ}
    (L : Lift (P e) (P f) (h e) (h f) T T') {k k' : ℤ} (hb : ¬(SC.full X L k k').Trv q)
    (h2 : 2 < pw (Fam (S (h e)) (sideA (h e) (sd x e k)) (sideB (h e) T (sd x f k'))))
    (h3 : pw (Fam (S (h e)) (sideA (h e) (sd x e k)) (sideB (h e) T (sd x f k'))) ≠ ⊤) :
    (SC.full X L k k').Big q :=
  by
  obtain ⟨W, Φ, Ψ, R⟩ :=
    exists_srec QuadMap.quadMap (hp e) (hp f) L (X.mono e (lt_add_one k))
      (X.mono f (lt_add_one k')) h3
  refine ⟨hb, W, Φ, Ψ, R, ?_⟩
  have h4 := R.width
  rw [show
      Fam (S (h e)) (sideA (h e) (Ioo (x e k) (x e (k + 1))))
          (sideB (h e) T (Ioo (x f k') (x f (k' + 1)))) =
        Fam (S (h e)) (sideA (h e) (sd x e k)) (sideB (h e) T (sd x f k'))
      from rfl] at h4
  rw [h4, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp] at h2
  exact (ENNReal.ofReal_lt_ofReal_iff R.pos).1 h2

variable [NeZero q] {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ} {a : ZMod p → ℂ}
  {θ : Pt p q → ℝ} {Z : Set ℂ} {Θ : ℂ → ℂ}

/-- **the class of a nontrivial side class is not trivial** -/
theorem trv_iff (N : Nest c r p q K a θ Z) (M : Mrk K U C Θ)
    (hA : ∀ i, Height.AnnularCover U (⋃ i, C i) (C i) (h i) (P i))
    {pt : ZMod p → ℤ → Pt p q} {R : ZMod p → ℂ → FL p q} {g : ZMod p → ℤ → FL p q}
    (Wo : Words r θ Θ P h x R g) (Si : ∀ e, Side r K a θ Θ (P e) (h e) e (x e) (pt e))
    (X : Marks q x) (b : SC P h x) : (b.cl pt R g).Triv ↔ b.Trv q :=
  by
  have A := ac_of M.holes hA
  refine ⟨Wo.trv_of A Si X fun e z hz z' hz' e1 e2 => ?_, Wo.cl_trv A Si X⟩
  exact
    strip_inj M hA N.toNestP (s := fun j => pt j 0) (fun j => (Si j).fl_pt _) e (Wo.rdr e)
      hz hz' (by rw [e1]) (by rw [e2])

/--
**Package B2.** `x`: the marks; `pt`: the petals of the sides; `R`, `g`: the words; `b`: the
family `S_♭`.
-/
theorem exists_flat (hq : 2 ≤ q) (N : Nest c r p q K a θ Z) (M : Mrk K U C Θ)
    (hUb : Bornology.IsBounded U)
    (hA : ∀ i, Height.AnnularCover U (⋃ i, C i) (C i) (h i) (P i)) :
    ∃ (x : ZMod p → ℤ → ℝ) (pt : ZMod p → ℤ → Pt p q) (R : ZMod p → ℂ → FL p q) (g :
      ZMod p → ℤ → FL p q),
      Marks q x ∧
        (∀ e, Side r K a θ Θ (P e) (h e) e (x e) (pt e)) ∧
          Words r θ Θ P h x R g ∧
            (∀ b : SC P h x, (b.cl pt R g).Triv ↔ b.Trv q) ∧
              ∃ (m : ℕ) (b : Fin m → SC P h x),
                m ≤ (3 * (q + 1) ^ 2 + q ^ 2) * p ∧
                  (∀ i, (b i).Big q) ∧
                    (∀ i j, i ≠ j → ¬(b i).Rel q (b j)) ∧
                      (∀ b' : SC P h x, b'.Big q → ∃ i, (b i).Rel q b') ∧
                        ∃ (W : Fin m × Bool → ℝ) (Q : Fin m × Bool → ℂ → ℂ),
                          Nc.Real r K a θ (Fin m × Bool) W Q fun i =>
                            if i.2 then (b i.1).cl pt R g else ((b i.1).cl pt R g).rev :=
  by
  have A := ac_of M.holes hA
  choose x pt Si using fun e => exists_side N M (A e) hUb
  have X : Marks q x := ⟨hq, fun e => (Si e).mono, fun e => (Si e).per⟩
  obtain ⟨R, g, Wo⟩ := exists_words N M A Si
  obtain ⟨m, b, h1, h2, h3, h4⟩ := exists_max M.holes hA X
  refine ⟨x, pt, R, g, X, Si, Wo, trv_iff N M hA Wo Si X, m, b, h1, h2, h3, h4, ?_⟩
  choose h5 W Φ Ψ h6 h7 using h2
  exact ⟨_, _, real N M hUb A (ends_of M.holes hA) X Si Wo b h5 h3 h6 h7⟩

end MLC.Sd

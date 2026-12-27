/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.KahnTreeBase

/-!
# The count of disks on the arcs of the Hubbard tree

See [Kah06, 4.8, 4.9] and [Jas26a, A.5, "The distances (2.2)"].

* `kahn_4_8`: every arc of the Hubbard tree between two disks `D_i`, `D_j` meets `P^{-p}(D)`
  between its ends.
* `count`: it meets at least `2^l - 1` other disks of level `p l`. -/

public section

noncomputable section
open Set Filter Topology Metric

namespace MLC.KahnTree
open MLC.Prim
open MLC.Thurston (z)
open MLC.AlignM (DD DT tree)

variable {a : ℂ} {p : ℕ} [NeZero p] {φ : Set ℂ → ℂ → ℂ} {V W : Set ℂ} {u v w x y : ℂ}

omit [NeZero p] in
lemma iter_DT {n l : ℕ} : w ∈ DT a p (n + l) ↔ (f a)^[l] w ∈ DT a p n := by
  change (f a)^[n + l] w ∈ (⋃ i, DD a p i) ↔ (f a)^[n] ((f a)^[l] w) ∈ ⋃ i, DD a p i
  rw [Function.iterate_add_apply]

omit [NeZero p] in
lemma iter_QQ (M : Model a p φ) (hJ : JordanFact) (hAF : ArcFact) {l : ℕ} :
    w ∈ QQ a φ l ↔ (f a)^[l] w ∈ QQ a φ 0 := by rw [QQ_eq M hJ hAF l]; rfl

lemma QQ_le {l : ℕ} : QQ a φ 0 ⊆ QQ a φ l := by
  induction l with
  | zero => exact subset_rfl
  | succ l ih => exact ih.trans (QQ_mono l)

/-- `P^p` preserves each `D_i` -/
lemma ret (M : Model a p φ) (Mo : Height.Model a p) (hx : x ∈ DT a p 0) :
    (f a)^[p] x ∈ connectedComponentIn (DT a p 0) x :=
  by
  obtain ⟨V, ⟨hV, i, hi⟩, h⟩ := (mem_DT M).1 hx
  rw [comp_DT M Mo ⟨hV, i, hi⟩ h]
  simp only [Function.iterate_zero, image_id_eq, id] at hi
  subst hi
  have h1 := U_image M.pos M.per M.cont.compact i p ⟨x, h, rfl⟩
  have e : U a (p + i) = U a i := by rw [← U_mod M (p + i), Nat.add_mod_left, U_mod M]
  rwa [e] at h1

/-- an end of an arc between two disks is not in the interior of `K(P)` -/
lemma not_center (M : Model a p φ) (Mo : Height.Model a p) (hJ : JordanFact) (hAF : ArcFact)
    {l : ℕ} (h : Ed (fill a) φ 0 (YY a l) (DT a p l) x y) (i : ℕ) : x ≠ z a i :=
  by
  intro e
  have B := dk M Mo hJ hAF l
  have hU : U a i ∈ 𝓝 x :=
    e ▸ (U_comp M.pos M.per i).isOpen.mem_nhds (z_mem_U M.pos M.per i)
  obtain ⟨ε, hε, hε'⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨r, r1, r2, r3⟩ :=
    M.cont.seg_near hAF (B.EK h.xE) (B.EK h.yE) h.ne (lt_min hε (dist_pos.2 h.ne.symm))
  refine h.int r r1 r2 (fun e => (r3.trans_le (min_le_right _ _)).ne (by rw [e])) ?_
  have h1 := DT_mono M 0 l
  rw [zero_add] at h1
  exact
    h1
      ((mem_DT M).2
        ⟨U a i, ⟨U_comp M.pos M.per i, i, by simp⟩,
          subset_closure (hε' (r3.trans_le (min_le_left _ _)))⟩)

/-- the image of an arc between two disks of level `l` under `P^l` -/
lemma ed_image (M : Model a p φ) (hJ : JordanFact) (hAF : ArcFact) {l : ℕ}
    (h : Ed (fill a) φ 0 (YY a l) (DT a p l) x y) :
    Ed (fill a) φ 0 (YY a 0) (DT a p 0) ((f a)^[l] x) ((f a)^[l] y) :=
  by
  have A := finA M hJ hAF l
  have hxK := A.sub h.xQ; have hyK := A.sub h.yQ
  obtain ⟨h1, h2⟩ := map_seg M hJ hAF hxK hyK h.int (n := l) (by omega)
  refine
    ⟨(iter_QQ M hJ hAF).1 h.xQ, (iter_QQ M hJ hAF).1 h.yQ, ?_, ?_, fun e =>
      h.ne (h1 (A.left hxK hyK) (A.right hxK hyK) e), ?_⟩
  · rw [← iter_DT, zero_add]; exact h.xE
  · rw [← iter_DT, zero_add]; exact h.yE
  · rw [← h2]
    rintro _ ⟨w, hw, rfl⟩ w1 w2
    rw [← iter_DT, zero_add]
    exact h.int w hw (fun e => w1 (by rw [e])) fun e => w2 (by rw [e])

/--
**[Kah06, Lemma 4.8]**, the statement on one arc: an arc of the Hubbard tree between two disks is
cut by the disks of level `p`.
Otherwise `P^p` maps it homeomorphically onto the arc between the same two disks, that is to
itself, and it fixes the ends. All its fixed points on the arc are repelling, which is impossible.
-/
theorem kahn_4_8 (M : Model a p φ) (Mo : Height.Model a p) (hJ : JordanFact) (hAF : ArcFact)
    (h : Ed (fill a) φ 0 (YY a 0) (DT a p 0) x y) :
    ∃ w ∈ seg (fill a) φ x y, w ≠ x ∧ w ≠ y ∧ w ∈ DT a p p :=
  by
  by_contra hcon
  push Not at hcon
  have B := dk M Mo hJ hAF 0
  have hxK := B.EK h.xE; have hyK := B.EK h.yE
  have hs : DT a p 0 ⊆ DT a p p := by simpa using DT_mono M (p := p) 0 p
  have hE : Ed (fill a) φ 0 (YY a p) (DT a p p) x y :=
    ⟨QQ_le h.xQ, QQ_le h.yQ, hs h.xE, hs h.yE, h.ne, hcon⟩
  have hI := ed_image M hJ hAF hE
  obtain ⟨h1, h2⟩ := map_seg M hJ hAF hxK hyK hcon (n := p) (by omega)
  have ex : x = (f a)^[p] x := B.bridge h hI (ret M Mo h.xE) (ret M Mo h.yE)
  have ey : y = (f a)^[p] y :=
    B.bridge (B.ed_symm h) (B.ed_symm hI) (ret M Mo h.yE) (ret M Mo h.xE)
  rw [← ex, ← ey] at h2
  refine
    no_repelling (M.cont.seg_spec hAF hxK hyK).1 h.ne (Pseudo.f_iter_diff a p) h1 h2 ex.symm
      ey.symm fun q hq hq' => ?_
  refine (M.rep p M.pos q hq').resolve_left ?_
  rintro ⟨i, rfl⟩
  have hz : z a i ∈ DT a p 0 :=
    (mem_DT M).2
      ⟨U a i, ⟨U_comp M.pos M.per i, i, by simp⟩, subset_closure (z_mem_U M.pos M.per i)⟩
  by_cases e1 : z a i = x
  · exact not_center M Mo hJ hAF h i e1.symm
  by_cases e2 : z a i = y
  · exact not_center M Mo hJ hAF (B.ed_symm h) i e2.symm
  exact h.int _ hq e1 e2 hz

/-- **[Kah06, Corollary 4.9]**: an arc of the Hubbard tree between two disks passes through `2^l -
1` other disks of level `p l`. -/
theorem count (M : Model a p φ) (Mo : Height.Model a p) (hJ : JordanFact) (hAF : ArcFact) (l : ℕ)
    : ∀ x y, Ed (fill a) φ 0 (YY a 0) (DT a p 0) x y →
    ∃ s : Finset (Set ℂ), s.card = 2 ^ l - 1 ∧ ∀ C ∈ s, ∃ w ∈ seg (fill a) φ x y,
        w ≠ x ∧ w ≠ y ∧ w ∈ DT a p (p * l) ∧ C = connectedComponentIn (DT a p (p * l)) w := by
  classical
  induction l with
  | zero => exact fun x y _ => ⟨∅, by simp, by simp⟩
  | succ l ih =>
    intro x y h
    have B := dk M Mo hJ hAF p
    have A := B.A
    have hs : DT a p 0 ⊆ DT a p p := by simpa using DT_mono M (p := p) 0 p
    have en : p * (l + 1) = p * l + p := by ring
    have hs' : DT a p p ⊆ DT a p (p * (l + 1)) := by rw [en, add_comm]; exact DT_mono M p _
    have hxK := A.sub (QQ_le h.xQ); have hyK := A.sub (QQ_le h.yQ)
    obtain ⟨m, m1, m2, m3, m4⟩ := kahn_4_8 M Mo hJ hAF h
    have hmQ := A.seg_sub (QQ_le h.xQ) (QQ_le h.yQ) m1
    have hmK := A.sub hmQ
    -- the disk of `m` is neither the one of `x` nor the one of `y`
    have far : ∀ q ∈ DT a p 0, q ∈ seg (fill a) φ x y → (∀ w ∈ seg (fill a) φ q m,
        w ≠ q → w ∉ DT a p 0) → q ≠ m → m ∉ connectedComponentIn (DT a p p) q := fun q hq hq1 hq2
        hne hm => by
      have e := comp_mono M Mo p hq
      rw [zero_add] at e
      rw [e] at hm
      exact hq2 m (A.right (A.segK hxK hyK hq1) hmK) hne.symm (connectedComponentIn_subset _ _ hm)
    -- one half
    have half : ∀ q ∈ DT a p 0, q ∈ seg (fill a) φ x y → (∀ w ∈ seg (fill a) φ q m,
        w ≠ q → w ∉ DT a p 0) → q ≠ m →
        ∃ s : Finset (Set ℂ), s.card = 2 ^ l - 1 ∧ ∀ C ∈ s, ∃ w ∈ seg (fill a) φ q m,
            w ≠ q ∧ w ∈ DT a p (p * (l + 1)) ∧ w ∉ DT a p p ∧ C = connectedComponentIn (DT a p (p
            * (l + 1))) w := by
      intro q hq hq1 hq2 hne
      have hqQ := A.seg_sub (QQ_le h.xQ) (QQ_le h.yQ) hq1
      have hqK := A.sub hqQ
      obtain ⟨x', hx', y', hy', hE⟩ := B.find hqQ hmQ (hs hq) m4 (far q hq hq1 hq2 hne)
      obtain ⟨s, s1, s2⟩ := ih _ _ (ed_image M hJ hAF hE)
      obtain ⟨-, i2⟩ := map_seg M hJ hAF (A.sub hE.xQ) (A.sub hE.yQ) hE.int (n := p) (by omega)
      have s3 : ∀ C ∈ s, ∃ w ∈ seg (fill a) φ x' y', w ≠ x' ∧ w ≠ y' ∧ w ∈ DT a p (p * (l + 1))
          ∧ C = connectedComponentIn (DT a p (p * l)) ((f a)^[p] w) := fun C hC => by
        obtain ⟨w, w1, w2, w3, w4, w5⟩ := s2 C hC
        rw [← i2] at w1
        obtain ⟨v, hv, rfl⟩ := w1
        exact ⟨v, hv, fun e => w2 (by rw [e]), fun e => w3 (by rw [e]),
            by rw [en]; exact iter_DT.2 w4, w5⟩
      choose! g g1 g2 g3 g4 g5 using s3
      refine ⟨s.image fun C => connectedComponentIn (DT a p (p * (l + 1))) (g C), ?_, ?_⟩
      · rw [Finset.card_image_of_injOn, s1]
        intro C hC C' hC' e
        have e : connectedComponentIn (DT a p (p * (l + 1))) (g C) = connectedComponentIn (DT a p
            (p * (l + 1))) (g C') := e
        rw [g5 C hC, g5 C' hC']
        refine connectedComponentIn_eq ?_
        have hsub : (f a)^[p] '' connectedComponentIn (DT a p (p * (l + 1))) (g C)
            ⊆ connectedComponentIn (DT a p (p * l)) ((f a)^[p] (g C)) := by
          refine (isPreconnected_connectedComponentIn.image _ (fit_cont a
              p).continuousOn).subset_connectedComponentIn ⟨_, mem_connectedComponentIn (g4 C hC),
              rfl⟩ ?_
          rintro _ ⟨w, hw, rfl⟩
          have := connectedComponentIn_subset _ _ hw
          rw [en] at this; exact iter_DT.1 this
        exact hsub ⟨g C', e ▸ mem_connectedComponentIn (g4 C' hC'), rfl⟩
      · intro C' hC'
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hC'
        have h3 := hE.int _ (g1 C hC) (g2 C hC) (g3 C hC)
        exact ⟨g C, A.sub' hqK hmK hx' hy' (g1 C hC), fun e => h3 (e ▸ hs hq), g4 C hC, h3, rfl⟩
    obtain ⟨t1, t2⟩ := A.split hxK hyK m1
    have hx1 : ∀ w ∈ seg (fill a) φ x m, w ≠ x → w ∉ DT a p 0 := fun w hw hne => h.int w (t1 ▸
        Or.inl hw) hne fun e => by
      have : y ∈ seg (fill a) φ x m ∩ seg (fill a) φ m y := ⟨e ▸ hw, A.right hmK hyK⟩
      rw [t2] at this; exact m3 this.symm
    have hy1 : ∀ w ∈ seg (fill a) φ y m, w ≠ y → w ∉ DT a p 0 := fun w hw hne => by
      rw [A.symm hmK hyK] at hw
      refine h.int w (t1 ▸ Or.inr hw) (fun e => ?_) hne
      have : x ∈ seg (fill a) φ x m ∩ seg (fill a) φ m y := ⟨A.left hxK hmK, e ▸ hw⟩
      rw [t2] at this; exact m2 this.symm
    obtain ⟨s, s1, s2⟩ := half x h.xE (A.left hxK hyK) hx1 m2.symm
    obtain ⟨s', s1', s2'⟩ := half y h.yE (A.right hxK hyK) hy1 m3.symm
    have B' := dk M Mo hJ hAF (p * (l + 1))
    set cp := connectedComponentIn (DT a p (p * (l + 1))) with hcp
    -- the disk of `m` is not in the two families
    have cm : ∀ w ∈ DT a p (p * (l + 1)), w ∉ DT a p p → cp w ≠ cp m := fun w hw hw' e => by
      have e1 : cp m = connectedComponentIn (DT a p p) m := by
        rw [hcp, en, add_comm]; exact comp_mono M Mo _ m4
      have hm : w ∈ cp w := mem_connectedComponentIn hw
      rw [e, e1] at hm
      exact hw' (connectedComponentIn_subset _ _ hm)
    have dj : Disjoint s s' := Finset.disjoint_left.2 fun C hC hC' => by
      obtain ⟨w, w1, w2, w3, w4, w5⟩ := s2 C hC
      obtain ⟨w', w1', w2', w3', w4', w5'⟩ := s2' C hC'
      rw [A.symm hmK hyK] at w1'
      have hwK := B'.EK w3; have hwK' := B'.EK w3'
      have hc := B'.seg_cp w3 (show w' ∈ cp w from w5 ▸ w5' ▸ mem_connectedComponentIn w3')
      refine cm w w3 w4 (connectedComponentIn_eq (hc ?_))
      have : seg (fill a) φ w w' = seg (fill a) φ w m ∪ seg (fill a) φ m w' := A.join hwK hmK hwK'
          (Subset.antisymm
        (t2 ▸ inter_subset_inter (A.sub' hxK hmK w1 (A.right hxK hmK)) (A.sub' hmK hyK (A.left hmK
            hyK) w1')) (singleton_subset_iff.2 ⟨A.right hwK hmK, A.left hmK hwK'⟩))
      rw [this]; exact Or.inl (A.right hwK hmK)
    refine ⟨insert (cp m) (s ∪ s'), ?_, fun C hC => ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_union_of_disjoint dj, s1, s1', pow_succ]
      · have := Nat.one_le_two_pow (n := l); omega
      · rw [Finset.mem_union]
        rintro (hC | hC)
        · obtain ⟨w, -, -, w3, w4, w5⟩ := s2 _ hC; exact cm w w3 w4 w5.symm
        · obtain ⟨w, -, -, w3, w4, w5⟩ := s2' _ hC; exact cm w w3 w4 w5.symm
    · rcases Finset.mem_insert.1 hC with rfl | hC
      · exact ⟨m, m1, m2, m3, hs' m4, rfl⟩
      rcases Finset.mem_union.1 hC with hC | hC
      · obtain ⟨w, w1, w2, w3, w4, w5⟩ := s2 C hC
        exact ⟨w, t1 ▸ Or.inl w1, w2, fun e => w4 (e ▸ hs h.yE), w3, w5⟩
      · obtain ⟨w, w1, w2, w3, w4, w5⟩ := s2' C hC
        rw [A.symm hmK hyK] at w1
        exact ⟨w, t1 ▸ Or.inr w1, fun e => w4 (e ▸ hs h.xE), w2, w3, w5⟩

/--
**[Kah06, Corollary 4.10]** in the plane, for any graph that describes the arcs between the disks
of level `p l`.
-/
theorem dist_ge (M : Model a p φ) (Mo : Height.Model a p) (hJ : JordanFact) (hAF : ArcFact)
    (l : ℕ) (h : Ed (fill a) φ 0 (YY a 0) (DT a p 0) x y) {T : Type} {G : SimpleGraph T}
    {j : Set ℂ → T} (hj : Function.Injective j)
    (hG :
      ∀ u v,
        G.Adj u v ↔
          ∃ x y,
            Ed (fill a) φ 0 (YY a (p * l)) (DT a p (p * l)) x y ∧
              u = j (connectedComponentIn (DT a p (p * l)) x) ∧
                v = j (connectedComponentIn (DT a p (p * l)) y)) :
    2 ^ l ≤
      G.dist (j (connectedComponentIn (DT a p (p * l)) x))
        (j (connectedComponentIn (DT a p (p * l)) y)) :=
  by
  have B₀ := dk M Mo hJ hAF 0
  have B := dk M Mo hJ hAF (p * l)
  have hs : DT a p 0 ⊆ DT a p (p * l) := by simpa using DT_mono M (p := p) 0 (p * l)
  have e :
    ∀ q ∈ DT a p 0,
      connectedComponentIn (DT a p (p * l)) q = connectedComponentIn (DT a p 0) q :=
    fun q hq => by
    have := comp_mono M Mo (p * l) hq
    rwa [zero_add] at this
  obtain ⟨s, s1, s2⟩ := count M Mo hJ hAF l x y h
  have h1 :=
    B.dist_le hj hG (x := x) (y := y) ⟨QQ_le h.xQ, hs h.xE⟩ ⟨QQ_le h.yQ, hs h.yE⟩
      (by rw [e x h.xE, e y h.yE]; exact B₀.ends' h) s fun C hC =>
      by
      obtain ⟨w, w1, w2, w3, w4, rfl⟩ := s2 C hC
      have h2 := h.int w w1 w2 w3
      refine ⟨fun e' => ?_, fun e' => ?_, w, w1, w4, rfl⟩
      · rw [e x h.xE] at e';
        exact h2 (connectedComponentIn_subset _ _ (e' ▸ mem_connectedComponentIn w4))
      · rw [e y h.yE] at e';
        exact h2 (connectedComponentIn_subset _ _ (e' ▸ mem_connectedComponentIn w4))
  have := Nat.one_le_two_pow (n := l)
  omega

end MLC.KahnTree

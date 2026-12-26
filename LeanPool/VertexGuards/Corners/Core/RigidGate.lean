/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.RigidDefs

/-! # Rigid fragments: what is left at the end of a case, and the inequality (9.2)

`MinS.last_two` is the count with which Lemma 9.5, Lemma 9.6(B), and
Lemma 9.7 end. The second part is Lemma 9.3: a vertex at which links inside `X`
are reflex, or a vertex with charge 0, satisfies the inequality. `MinS.rigid_last` puts both
together. The
definitions are in `RigidDefs`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c s s' u x y : D} {k : ℕ}
  {X : Finset D} {p v c₁ c₂ : V} {A : Finset V}

/-! ## 1. Small facts -/

/-- if a link inside `X` is reflex at a vertex, this vertex is not convex in `X` -/
theorem gate_tot_ge (M : Min r S d k) (hX : S.TSet X) (hs : S.Mk s) (h1 : s ∈ X)
    (h2 : S.lk s ∈ X) : 1 ≤ (S.res X).tot (S.org s) := by
  classical
  obtain ⟨ln, o, hP⟩ := M.ok
  have hg := M.glued
  have e : S.org (S.nx (S.lk s)) = S.org s := hg.dst_lk hs.1
  have hb : S.nx (S.lk s) ∈ X := hX.2 _ h2
  have hne : s ≠ S.nx (S.lk s) := fun e1 => hP.back_ne hs.1 e1.symm
  rw [(S.res X).tot_eq (S.org s)]
  change 1 ≤ ∑ x ∈ X.filter (fun x => S.org x = S.org s), S.ang x
  have hsub : ({s, S.nx (S.lk s)} : Finset D) ⊆ X.filter fun x => S.org x = S.org s := by
    intro x hx
    rcases Finset.mem_insert.1 hx with e1 | hx
    · exact Finset.mem_filter.2 ⟨by rw [e1]; exact h1, by rw [e1]⟩
    · have e1 := Finset.mem_singleton.1 hx
      exact Finset.mem_filter.2 ⟨by rw [e1]; exact hb, by rw [e1]; exact e⟩
  have h5 : ∑ x ∈ ({s, S.nx (S.lk s)} : Finset D), S.ang x ≤
      ∑ x ∈ X.filter (fun x => S.org x = S.org s), S.ang x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ =>
      (hP.pos x (hX.1 (Finset.mem_filter.1 hx).1)).le
  rw [Finset.sum_pair hne] at h5
  exact hs.2.trans h5

/-- the end of a loaded wall is not the apex of a plain triangle; Proposition 5.3(a) -/
theorem gate_v0_wish (M : Min r S d k) (hx : x ∈ S.A) (hw : 0 < S.dm x) : S.v0 (S.dst x) = 0 := by
  have hg := M.glued
  have hwx : S.Wall x := ⟨hx, hg.dmW x hx hw⟩
  obtain ⟨m, ρ, R⟩ := M.exists_row (hg.nxA x hx)
  obtain ⟨i, hi, e⟩ := R.index (hg.nxA x hx) rfl
  have e1 : S.pv (ρ i) = x := by rw [e, hg.pv_nx hx]
  have e2 : i = m - 1 := (R.wall_pv_iff hi).1 (by rw [e1]; exact hwx)
  have h1 : S.dm (S.pv (ρ (m - 1))) ≠ 0 := by
    rw [← e2, e1]
    omega
  exact M.wish_end R (Or.inr h1)

/-- a vertex of a triangle is an end of its side `c` or the vertex opposite `c` -/
theorem gate_corner (hg : S.Glued) (hy : y ∈ S.A) (hc : c ∈ S.tri y)
    (e : S.org y = v ∨ S.dst y = v) : S.org c = v ∨ S.dst c = v ∨ S.apex c = v := by
  have hcA := hg.tri_sub hy hc
  rcases mem_tri.1 (hg.mem_tri_symm hy hc) with e1 | e1 | e1
  · rw [e1] at e
    exact e.elim Or.inl fun h => Or.inr (Or.inl h)
  · rw [e1] at e
    exact e.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr h)
  · rw [e1, hg.dst_pv hcA] at e
    exact e.elim (fun h => Or.inr (Or.inr h)) Or.inl

/-- if the side `u` of `X` at a link to the rest starts at a vertex `c` other than `p`, its
triangle `E_c` is
not plain -/
theorem MinS.gate_no_wt (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p)
    (hu : u ∈ S.exits X) (hp : S.org u ≠ p) : ¬ S.HasWT u := by
  have hX := h.ts M
  obtain ⟨huX, hl, -⟩ := mem_exits.1 hu
  have huA := hX.1 huX
  have e1 : S.dst u = p := by
    rcases h.exit_p M hu with ⟨e, -⟩ | ⟨e, -⟩
    · exact absurd e hp
    · exact e
  rintro ⟨c, hc, hw⟩
  have hcX : c ∈ X := hX.tri_sub huX hc
  rcases mem_tri.1 hc with e | e | e
  · exact hw.1.1.2 (by rw [e]; exact hl)
  · exact (hi c hcX hw.1.1).1 (by rw [e]; exact e1)
  · refine h.quiet M hcX hw.1 ?_
    change S.org (S.pv c) = p
    rw [e, M.glued.pv_pv huA]
    exact e1

open Classical in
/-- **The second of the two lemmas: what is left are the two ends of one loaded wall.** `F` is a
set of
vertices that are not convex and whose charge is already accounted for. If the other vertices
except `p` have
together a charge of at most 2, there is a loaded wall `q` in `X` such that every convex vertex
other than `p`
is an end of `q`, and every vertex other than `p`, the ends of `q`, and the vertices in `F` has
charge 0 -/
theorem MinS.last_two (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p) {F : Finset V}
    (hF : ∀ v ∈ F, ¬ (S.res X).tot v < 1)
    (hs : ∑ v ∈ (S.nms X).erase p \ F, S.net X v ≤ 2)
    (hu : ∀ v, ¬ S.Unc d X v ∧ ¬ S.mir.Unc d X v)
    (hd : ∀ v A, v ≠ p → (S.res X).tot v < 1 → S.Pay X v A → Disjoint A F) :
    ∃ q ∈ X, 0 < S.dm q ∧
      (∀ v ∈ S.nms X, v ≠ p → (S.res X).tot v < 1 → v = S.org q ∨ v = S.dst q) ∧
      ∀ v ∈ S.nms X, v ≠ p → v ∉ F → v ≠ S.org q → v ≠ S.dst q → S.net X v = 0 := by
  classical
  have hX := h.ts M
  have hg := M.glued
  have hnn : ∀ v, 0 ≤ S.net X v := fun v => M.net_nonneg hX v
  -- a convex vertex other than `p` is one of these other vertices, and its charge is at least 1
  have hcv : ∀ v ∈ S.nms X, v ≠ p → (S.res X).tot v < 1 →
      v ∈ (S.nms X).erase p \ F ∧ 1 ≤ S.net X v := fun v hv hp hl =>
    ⟨Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hp, hv⟩, fun hvF => hF v hvF hl⟩,
      (M.net_convex hX hv hl).2.2⟩
  -- outside a set with charge 2 nothing is left
  have hrest : ∀ B ⊆ (S.nms X).erase p \ F, 2 ≤ ∑ v ∈ B, S.net X v →
      ∀ v ∈ (S.nms X).erase p \ F, v ∉ B → S.net X v = 0 := by
    intro B hB h2 v hv hvB
    have h3 : ∑ w ∈ insert v B, S.net X w ≤ ∑ w ∈ (S.nms X).erase p \ F, S.net X w :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset hv hB) fun w _ _ => hnn w
    rw [Finset.sum_insert hvB] at h3
    have h4 := hnn v
    linarith
  -- a set with charge 2 that consists of ends of a loaded wall
  have fin : ∀ q ∈ X, 0 < S.dm q → ∀ B ⊆ (S.nms X).erase p \ F, 2 ≤ ∑ v ∈ B, S.net X v →
      (∀ v ∈ B, v = S.org q ∨ v = S.dst q) →
      ∃ q ∈ X, 0 < S.dm q ∧
        (∀ v ∈ S.nms X, v ≠ p → (S.res X).tot v < 1 → v = S.org q ∨ v = S.dst q) ∧
        ∀ v ∈ S.nms X, v ≠ p → v ∉ F → v ≠ S.org q → v ≠ S.dst q → S.net X v = 0 := by
    intro q hq hw B hB h2 hBq
    refine ⟨q, hq, hw, fun v hv hp hl => ?_, fun v hv hp hvF n1 n2 => ?_⟩
    · obtain ⟨h3, h4⟩ := hcv v hv hp hl
      by_contra hn
      have h5 := hrest B hB h2 v h3 fun hvB => hn (hBq v hvB)
      omega
    · exact hrest B hB h2 v (Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hp, hv⟩, hvF⟩)
        fun hvB => (hBq v hvB).elim n1 n2
  -- a convex vertex that has a share in a charge of 2, and another convex vertex
  have pay : ∀ v w A, v ≠ p → w ∈ S.nms X → w ≠ p → v ≠ w → (S.res X).tot v < 1 →
      (S.res X).tot w < 1 → S.Pay X v A →
      ∃ q ∈ X, 0 < S.dm q ∧
        (∀ v ∈ S.nms X, v ≠ p → (S.res X).tot v < 1 → v = S.org q ∨ v = S.dst q) ∧
        ∀ v ∈ S.nms X, v ≠ p → v ∉ F → v ≠ S.org q → v ≠ S.dst q → S.net X v = 0 := by
    intro v w A hvp hw hwp hvw tv tw hA
    have hAsub : A ⊆ (S.nms X).erase p \ F := by
      intro a ha
      refine Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨fun e => ?_, hA.sub ha⟩,
        Finset.disjoint_left.1 (hd v A hvp tv hA) ha⟩
      rw [e] at ha
      exact Pay.not_p M h hvp hA ha
    have hwA : w ∈ A := by
      by_contra hn
      obtain ⟨h3, h4⟩ := hcv w hw hwp tw
      have h5 := hrest A hAsub hA.two w h3 hn
      omega
    rcases hA.who with ⟨h1, -⟩ | ⟨q, hq, hcw, -, h2⟩ | ⟨q, hq, hcw, h2, h3⟩
    · exact absurd (h1 w hwA).symm hvw
    · exact fin q hq hcw.1 A hAsub hA.two h2
    · exfalso
      have hqA := hX.1 hq
      have e : w = S.apex q := (h2 w hwA).resolve_left hvw.symm
      obtain ⟨-, c1, c2⟩ := h.capWish_in M hq hcw
      have hge : 1 ≤ (S.res X).tot (S.apex q) := by
        rcases h3 with ⟨-, hm, -⟩ | ⟨-, hm, -⟩
        · exact gate_tot_ge M hX hm (hX.pv_mem hq) c1
        · have hnA := hg.nxA q hqA
          have hll : S.lk (S.lk (S.nx q)) = S.nx q := hg.lk2 _ hnA
          have hln : S.Link (S.nx q) := by
            have h4 := hm.1.symm hg
            rwa [hll] at h4
          have h5 := gate_tot_ge M hX hm c2 (by rw [hll]; exact hX.2 q hq)
          have e5 : S.org (S.lk (S.nx q)) = S.apex q := hg.ends _ hln
          rwa [e5] at h5
      rw [← e] at hge
      linarith
  -- two convex vertices other than `p`
  obtain ⟨a, ha, b, hb, c, hc, n1, n2, n3, ta, tb, tc, -⟩ := h.three M hi
  have two : ∃ v w, v ∈ S.nms X ∧ w ∈ S.nms X ∧ v ≠ w ∧ v ≠ p ∧ w ≠ p ∧ (S.res X).tot v < 1 ∧
      (S.res X).tot w < 1 := by
    by_cases e1 : a = p
    · exact ⟨b, c, hb, hc, n3, fun e => n1 (e1.trans e.symm), fun e => n2 (e1.trans e.symm), tb, tc⟩
    · by_cases e2 : b = p
      · exact ⟨a, c, ha, hc, n2, e1, fun e => n3 (e2.trans e.symm), ta, tc⟩
      · exact ⟨a, b, ha, hb, n1, e1, e2, ta, tb⟩
  obtain ⟨v, w, hv, hw, hvw, hvp, hwp, tv, tw⟩ := two
  rcases h.pay M hv hvp tv with ⟨A, hA⟩ | ⟨q, hq, hf, hqv⟩ | hU | hU
  · exact pay v w A hvp hw hwp hvw tv tw hA
  · rcases h.pay M hw hwp tw with ⟨A, hA⟩ | ⟨q', hq', hf', hqw⟩ | hU | hU
    · exact pay w v A hwp hv hvp hvw.symm tw tv hA
    · have e : q = q' := (h.free_unique M rfl hi).1 q hq q' hq' hf hf'
      rw [← e] at hqw
      obtain ⟨v1, v2⟩ := hcv v hv hvp tv
      obtain ⟨w1, w2⟩ := hcv w hw hwp tw
      refine fin q hq hf.1 {v, w} ?_ ?_ ?_
      · intro u hu
        rcases Finset.mem_insert.1 hu with e1 | hu
        · rw [e1]
          exact v1
        · rw [Finset.mem_singleton.1 hu]
          exact w1
      · rw [Finset.sum_pair hvw]
        omega
      · intro u hu
        rcases Finset.mem_insert.1 hu with e1 | hu
        · rw [e1]
          exact hqv.imp Eq.symm Eq.symm
        · rw [Finset.mem_singleton.1 hu]
          exact hqw.imp Eq.symm Eq.symm
    · exact absurd hU (hu w).1
    · exact absurd hU (hu w).2
  · exact absurd hU (hu v).1
  · exact absurd hU (hu v).2

/-! ## 2. The inequality (9.2). Here `u` is the side of `E_c` that starts at `c` -/

/-- **Lemma 9.3(a)**: if a link inside `X` that is not a side of `E_c` is reflex at `c`, the
inequality holds. Its two triangles have together at least 180 degrees at `c`, and all of `S` has
less than
360 degrees there -/
theorem gate_of_mark (M : Min r S d k) (hX : S.TSet X) (hu : u ∈ X) (hs : S.Mk s) (h1 : s ∈ X)
    (h2 : S.lk s ∈ X) (e : S.org s = S.org u) (n1 : s ≠ u) (n2 : S.nx (S.lk s) ≠ u) :
    S.GateOK X u := by
  classical
  obtain ⟨ln, o, hP⟩ := M.ok
  have hg := M.glued
  have hsA := hX.1 h1
  have huA := hX.1 hu
  have e1 : S.org (S.nx (S.lk s)) = S.org u := (hg.dst_lk hs.1).trans e
  have hb : S.nx (S.lk s) ∈ X := hX.2 _ h2
  have hne : s ≠ S.nx (S.lk s) := fun e2 => hP.back_ne hs.1 e2.symm
  have m1 : u ∉ ({s, S.nx (S.lk s)} : Finset D) := by
    intro hm
    rcases Finset.mem_insert.1 hm with e2 | hm
    · exact n1 e2.symm
    · exact n2 (Finset.mem_singleton.1 hm).symm
  have hsub : (S.A \ X).filter (fun x => S.org x = S.org u) ∪ {u, s, S.nx (S.lk s)} ⊆
      S.A.filter fun x => S.org x = S.org u := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 a1).1, a2⟩
    · rcases Finset.mem_insert.1 hx with e2 | hx
      · rw [e2]
        exact Finset.mem_filter.2 ⟨huA, rfl⟩
      · rcases Finset.mem_insert.1 hx with e2 | hx
        · rw [e2]
          exact Finset.mem_filter.2 ⟨hsA, e⟩
        · rw [Finset.mem_singleton.1 hx]
          exact Finset.mem_filter.2 ⟨hX.1 hb, e1⟩
  have hdis : Disjoint ((S.A \ X).filter fun x => S.org x = S.org u) {u, s, S.nx (S.lk s)} := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have a1 : x ∉ X := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hx).1).2
    rcases Finset.mem_insert.1 hx' with e2 | hx'
    · exact a1 (by rw [e2]; exact hu)
    · rcases Finset.mem_insert.1 hx' with e2 | hx'
      · exact a1 (by rw [e2]; exact h1)
      · exact a1 (by rw [Finset.mem_singleton.1 hx']; exact hb)
  have h5 : ∑ x ∈ (S.A \ X).filter (fun x => S.org x = S.org u) ∪ {u, s, S.nx (S.lk s)}, S.ang x ≤
      ∑ x ∈ S.A.filter (fun x => S.org x = S.org u), S.ang x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ =>
      (hP.pos x (Finset.mem_filter.1 hx).1).le
  rw [Finset.sum_union hdis, Finset.sum_insert m1, Finset.sum_pair hne] at h5
  have h6 : S.tot (S.org u) < 2 := hP.lt2 _
  rw [S.tot_eq (S.org u)] at h6
  have h7 : 1 ≤ S.ang s + S.ang (S.nx (S.lk s)) := hs.2
  have h8 : (S.res (S.A \ X)).tot (S.org u) =
      ∑ x ∈ (S.A \ X).filter (fun x => S.org x = S.org u), S.ang x :=
    (S.res (S.A \ X)).tot_eq (S.org u)
  unfold GateOK
  rw [h8]
  linarith

/-- **Lemma 9.3(b)**: if two links inside `X` are reflex at `c`, the inequality holds, because only
one side of `E_c` at `c` is a link inside `X` -/
theorem MinS.gate_of_two (M : Min r S d k) (h : MinS r S d X p 0)
    (hu : S.GateD X p u) (hs : S.Mk s) (h1 : s ∈ X) (h2 : S.lk s ∈ X) (e : S.org s = S.org u)
    (hs' : S.Mk s') (h1' : s' ∈ X) (h2' : S.lk s' ∈ X) (e' : S.org s' = S.org u) (hne : s ≠ s') :
    S.GateOK X u := by
  have hX := h.ts M
  have hg := M.glued
  obtain ⟨huX, hex, -⟩ := hu
  have huA := hX.1 huX
  by_contra hn
  have key : ∀ t, S.Mk t → t ∈ X → S.lk t ∈ X → S.org t = S.org u →
      t = u ∨ S.nx (S.lk t) = u := by
    intro t a1 a2 a3 a4
    by_contra hc
    exact hn (gate_of_mark M hX huX a1 a2 a3 a4 (fun e1 => hc (Or.inl e1))
      fun e1 => hc (Or.inr e1))
  have key2 : ∀ t, t ∈ X → S.Mk t → S.nx (S.lk t) = u → S.lk (S.pv u) = t := by
    intro t a1 a2 a3
    rw [← a3, hg.pv_nx a2.1.2.1, hg.lk2 _ (hX.1 a1)]
  rcases key s hs h1 h2 e with a | a <;> rcases key s' hs' h1' h2' e' with b | b
  · exact hne (a.trans b.symm)
  · rcases hex with e1 | e1
    · exact (mem_exits.1 e1).2.2 (by rw [← a]; exact h2)
    · exact (mem_exits.1 e1).2.2 (by rw [key2 s' h1' hs' b]; exact h1')
  · rcases hex with e1 | e1
    · exact (mem_exits.1 e1).2.2 (by rw [← b]; exact h2')
    · exact (mem_exits.1 e1).2.2 (by rw [key2 s h1 hs a]; exact h1)
  · exact hne ((key2 s h1 hs a).symm.trans (key2 s' h1' hs' b))

/-- if the inequality does not hold at `c`, a pair that counts in `U` there consists of the other
side of
`E_c` at `c` and the triangle behind it -/
theorem MinS.gate_unit (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p)
    (hu : u ∈ S.exits X) (hp : S.org u ≠ p) (hn : ¬ S.GateOK X u) (hy : y ∈ X) (hw : S.HasWT y)
    (hl : S.lk y ∈ X)
    (hm : (S.Mk y ∧ S.org y = S.org u) ∨ (S.Mk (S.lk y) ∧ S.dst y = S.org u)) :
    y = S.lk (S.pv u) ∧ S.Mk y ∧ S.org y = S.org u := by
  have hX := h.ts M
  have hg := M.glued
  obtain ⟨huX, -, hout⟩ := mem_exits.1 hu
  have hyA := hX.1 hy
  have hyy : S.lk (S.lk y) = y := hg.lk2 _ hyA
  rcases hm with ⟨m, e⟩ | ⟨m, e⟩
  · refine ⟨?_, m, e⟩
    by_contra hc
    refine hn (gate_of_mark M hX huX m hy hl e (fun e1 => hout (by rw [← e1]; exact hl))
      fun e1 => hc ?_)
    rw [← e1, hg.pv_nx m.1.2.1, hyy]
  · exfalso
    have hly : S.Link y := by
      have h1 := m.1.symm hg
      rwa [hyy] at h1
    refine hn (gate_of_mark M hX huX m hl (by rw [hyy]; exact hy) ((hg.ends y hly).trans e)
      (fun e1 => hout (by rw [← e1, hyy]; exact hy)) fun e1 => ?_)
    rw [hyy] at e1
    refine h.gate_no_wt M hi hu hp ?_
    unfold HasWT
    rw [← e1, hg.tri_nx hyA]
    exact hw

/-- Lemma 9.3(c), if the link to the rest starts at `c` -/
theorem MinS.gate_zero (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p)
    (hu : u ∈ S.exits X) (hp : S.org u ≠ p) (h0 : S.net X (S.org u) = 0) : S.GateOK X u := by
  classical
  have hX := h.ts M
  have hg := M.glued
  obtain ⟨huX, hl, -⟩ := mem_exits.1 hu
  have hE := h.exact M hi
  have hwu : (S.res X).Wall u := (wall_res hX.1).2 (Or.inr hu)
  have c1 : (S.res X).cop (S.org u) = 1 := h.cop_one M ⟨u, huX, rfl⟩ hp
  unfold net at h0
  rw [c1] at h0
  -- in `X`, only one wall starts at `c`, and this is the link `u` to the rest
  have start : ∀ q ∈ X, S.Wall q → S.org q ≠ S.org u := by
    intro q hq hw e
    have e1 : q = u := hE q u ((wall_res hX.1).2 (Or.inl ⟨hw, hq⟩)) hwu e
    exact hw.2 (by rw [e1]; exact hl)
  by_cases hq : ∃ q ∈ X, 0 < S.dm q ∧ (S.org q = S.org u ∨ S.dst q = S.org u)
  · exfalso
    obtain ⟨q, hqX, hw, hqv⟩ := hq
    have hqA := hX.1 hqX
    have hwq : S.Wall q := ⟨hqA, hg.dmW q hqA hw⟩
    have e1 : S.dst q = S.org u := hqv.resolve_left (start q hqX hwq)
    have hE1 : S.E X (S.org u) = 1 := by
      rw [← e1]
      exact (M.E_eq hX hqX hw).2
    have hU0 : S.U X (S.org u) = 0 := by
      unfold U
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro y hy ⟨⟨c, hc, hwc⟩, hly, hm⟩
      have hyA := hX.1 hy
      have hcX : c ∈ X := hX.tri_sub hy hc
      have hcA := hX.1 hcX
      have e2 : S.org y = S.org u ∨ S.dst y = S.org u := hm.imp And.right And.right
      rcases gate_corner hg hyA hc e2 with e3 | e3 | e3
      · exact start c hcX hwc.1.1 e3
      · have e4 : c = q := M.exact_dst hwc.1.1 hwq (e3.trans e1.symm)
        have e5 : S.dm c = 0 := hwc.1.2
        rw [e4] at e5
        omega
      · have h3 : S.v0 (S.dst q) = 0 := gate_v0_wish M hqA hw
        have h4 : 1 ≤ S.v0 (S.org (S.pv c)) :=
          v0_pos (hg.pvA hcA) (by rw [hg.nx_pv hcA]; exact hwc.1)
        have e6 : S.org (S.pv c) = S.dst q := e3.trans e1.symm
        rw [e6] at h4
        omega
    omega
  · have hE0 : S.E X (S.org u) = 0 := by
      unfold E
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro q hqX ⟨h1, h2⟩
      exact hq ⟨q, hqX, h1, h2⟩
    by_contra hn
    have hU1 : S.U X (S.org u) ≤ 1 := by
      unfold U
      refine Finset.card_le_one.2 fun y hy y' hy' => ?_
      obtain ⟨a1, a2, a3, a4⟩ := Finset.mem_filter.1 hy
      obtain ⟨b1, b2, b3, b4⟩ := Finset.mem_filter.1 hy'
      exact (h.gate_unit M hi hu hp hn a1 a2 a3 a4).1.trans
        (h.gate_unit M hi hu hp hn b1 b2 b3 b4).1.symm
    omega

/-- **Lemma 9.3(c)**: if `c` has charge 0, the inequality holds -/
theorem MinS.gate_of_net_zero (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p)
    (hu : S.GateD X p u) (h0 : S.net X (S.org u) = 0) : S.GateOK X u := by
  have hX := h.ts M
  have hg := M.glued
  have huA := hX.1 hu.1
  rcases hu.2.1 with e | e
  · exact h.gate_zero M hi e hu.2.2 h0
  · have e1 : S.mir.org (S.pv u) = S.org u := by rw [mir_org hg (hg.pvA huA), hg.dst_pv huA]
    refine (mir_gateOK hg hX hu.1).1 ?_
    refine MinS.gate_zero M.mir (mir_minS.2 h) ((mir_inn hg hX).2 hi) ?_ ?_ ?_
    · rw [mir_exits]
      exact e
    · rw [e1]
      exact hu.2.2
    · rw [e1, mir_net hg hX]
      exact h0

/-- `MinS.gate_of_last`, if the link to the rest starts at `c`; `y` is a side of the junction `J`
of the
critical pair -/
theorem MinS.gate_one (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p)
    (hu : u ∈ S.exits X) (hp : S.org u ≠ p) (h1 : S.net X (S.org u) = 1) (ht : S.Idle (S.org u))
    (hy : y ∈ X) (ey : S.org y = S.org u) (hne : y ≠ u) (hny : ¬ S.HasWT y) : S.GateOK X u := by
  classical
  have hX := h.ts M
  have hg := M.glued
  obtain ⟨huX, hl, -⟩ := mem_exits.1 hu
  have hE := h.exact M hi
  have hwu : (S.res X).Wall u := (wall_res hX.1).2 (Or.inr hu)
  have c1 : (S.res X).cop (S.org u) = 1 := h.cop_one M ⟨u, huX, rfl⟩ hp
  unfold net at h1
  rw [c1] at h1
  by_contra hn
  have hE0 : S.E X (S.org u) = 0 := by
    unfold E
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro q hqX ⟨h2, h3⟩
    have h4 := ht.2 q (hX.1 hqX) h3
    omega
  have hU : 0 < S.U X (S.org u) := by omega
  unfold U at hU
  obtain ⟨t, ht'⟩ := Finset.card_pos.1 hU
  obtain ⟨htX, hwt, hlt, hmt⟩ := Finset.mem_filter.1 ht'
  obtain ⟨e1, m, e2⟩ := h.gate_unit M hi hu hp hn htX hwt hlt hmt
  have htA := hX.1 htX
  -- the wall of the triangle of `t` ends at `c`
  have hpt : S.Wall (S.pv t) := by
    obtain ⟨c, hc, hw⟩ := hwt
    rcases mem_tri.1 hc with e | e | e
    · exact absurd (show S.Link c by rw [e]; exact m.1) hw.1.1.2
    · exfalso
      have h3 : 1 ≤ S.v0 (S.org t) := v0_pos htA (by rw [← e]; exact hw.1)
      have h4 : S.v0 (S.org u) = 0 := ht.1
      rw [e2] at h3
      omega
    · rw [← e]
      exact hw.1.1
  -- the fan of `c` in `X` would consist of `E_c` and the triangle of `t` only
  obtain ⟨ln, o, hP⟩ := M.ok.part hX (h.connX M)
  obtain ⟨n, σ, R⟩ := hP.exists_row hE (x := y) hy
  obtain ⟨i, hin, ei⟩ := R.index (x := y) hy rfl
  have w0 : σ 0 = u := hE _ _ R.first hwu ((R.org_eq R.pos).trans ey)
  have i0 : i ≠ 0 := by
    intro e
    rw [e] at ei
    exact hne (ei.symm.trans w0)
  have s1 : σ (0 + 1) = S.lk (S.pv (σ 0)) := R.succ (i := 0) (by omega)
  have s2 : σ 1 = t := by
    rw [e1, ← w0]
    exact s1
  have hw1 : (S.res X).Wall ((S.res X).pv (σ 1)) := by
    rw [s2]
    exact (wall_res hX.1).2 (Or.inl ⟨hpt, hX.pv_mem htX⟩)
  have s3 : 1 = n - 1 := (R.wall_pv_iff (i := 1) (by omega)).1 hw1
  have s4 : i = 1 := by omega
  rw [s4, s2] at ei
  exact hny (by rw [← ei]; exact hwt)

/-- **An exceptional vertex `c` with charge 1**, if it is the target of a critical pair in `X`:
the inequality
holds. This is the last step in the proof of Lemma 9.7: the plain triangle that lowers the
charge is the last one in the fan of `c`, and the junction `J` lies between it and `E_c` -/
theorem MinS.gate_of_last (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p)
    (hu : S.GateD X p u) (h1 : S.net X (S.org u) = 1) (ht : S.Idle (S.org u))
    (f : S.FFlag d c ∨ S.DFlag d c) (hc : c ∈ X) (e : S.target c = S.org u) :
    S.GateOK X u := by
  have hX := h.ts M
  have hg := M.glued
  obtain ⟨hw, hj, -, -⟩ := M.flag_jn f
  have hbX : S.nb c ∈ X := (h.inner_nb M hi hc hw).1
  have hbA := hX.1 hbX
  have haX : S.pv (S.nb c) ∈ X := hX.pv_mem hbX
  have haA := hX.1 haX
  have hna : ¬ S.HasWT (S.pv (S.nb c)) := by
    rintro ⟨c', hc', hw'⟩
    rw [hg.tri_pv hbA] at hc'
    exact hw'.1.1.2 (hj c' hc')
  have huA := hX.1 hu.1
  have ea : S.org (S.pv (S.nb c)) = S.org u := e
  rcases hu.2.1 with e1 | e1
  · refine h.gate_one M hi e1 hu.2.2 h1 ht haX ea (fun e2 => ?_) hna
    have e3 : S.dst u = p := by
      rcases h.exit_p M e1 with ⟨e, -⟩ | ⟨e, -⟩
      · exact absurd e hu.2.2
      · exact e
    refine (hi c hc hw.1.1).1 ?_
    rw [← hw.dst_pv_nb M, e2]
    exact e3
  · have e2 : S.mir.org (S.pv u) = S.org u := by rw [mir_org hg (hg.pvA huA), hg.dst_pv huA]
    have e3 : S.org (S.pv u) = p := by
      rcases h.exit_p M e1 with ⟨e, -⟩ | ⟨e, -⟩
      · exact e
      · rw [hg.dst_pv huA] at e
        exact absurd e hu.2.2
    refine (mir_gateOK hg hX hu.1).1 ?_
    refine MinS.gate_one (y := S.pv (S.pv (S.nb c))) M.mir (mir_minS.2 h)
      ((mir_inn hg hX).2 hi) ?_ ?_ ?_ ?_ (hX.pv_mem haX) ?_ (fun e4 => ?_) ?_
    · rw [mir_exits]
      exact e1
    · rw [e2]
      exact hu.2.2
    · rw [e2, mir_net hg hX]
      exact h1
    · rw [e2]
      exact (mir_idle M _).2 ht
    · rw [e2, mir_org hg (hg.pvA haA), hg.dst_pv haA]
      exact ea
    · refine h.quiet M hc hw.1 ?_
      have e5 : S.org (S.pv (S.pv (S.nb c))) = S.apex c := by
        rw [hg.pv_pv hbA]
        exact hw.org_nx_nb M
      rw [← e5, e4]
      exact e3
    · rw [mir_hasWT hg (hg.pvA haA)]
      unfold HasWT
      rw [hg.tri_pv haA]
      exact hna

open Classical in
/-- **What is left at the end of a case, and the inequality**: under the hypotheses of
`MinS.last_two`, `X` is
rigid if the inequality holds at the vertices in `F` -/
theorem MinS.rigid_last (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p) {F : Finset V}
    (hF : ∀ v ∈ F, ¬ (S.res X).tot v < 1)
    (hs : ∑ v ∈ (S.nms X).erase p \ F, S.net X v ≤ 2)
    (hu : ∀ v, ¬ S.Unc d X v ∧ ¬ S.mir.Unc d X v)
    (hd : ∀ v A, v ≠ p → (S.res X).tot v < 1 → S.Pay X v A → Disjoint A F)
    (hg : ∀ u, S.GateD X p u → S.org u ∈ F → S.GateOK X u) : S.IsRigid X p := by
  obtain ⟨q, _, _, h1, h2⟩ := h.last_two M hi hF hs hu hd
  refine ⟨S.org q, S.dst q, h.rigid_of M hi h1 fun u hu e1 e2 => ?_⟩
  by_cases e : S.org u ∈ F
  · exact hg u hu e
  · exact h.gate_of_net_zero M hi hu (h2 _ (mem_nms.2 ⟨u, hu.1, rfl⟩) hu.2.2 e e1 e2)

end Reg
end VertexGuards

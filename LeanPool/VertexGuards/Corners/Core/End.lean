/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.Outer
public import LeanPool.VertexGuards.Corners.Core.Rigid
public import LeanPool.VertexGuards.Corners.Core.Cap

/-! # The end of the proof

Section 11 and Theorem 2.8 (`K : KStatement`). Let `M : Min r S d k` be a smallest
counterexample.

1. There is no smallest nontrivial fragment (`MinSide.false`). So every fragment without the root
`d` is
  trivial (`Min.sides_cap`); this is Proposition 6.2.
2. So every loaded triangle is a fragment M_j of a hub, and every vertex is the apex of a plain
triangle or
  the end of a loaded wall (`Min.no_free`, Lemma 11.1).
3. So there is no critical pair in `S` (`Min.no_fflag` and `Min.no_dflag`, Lemma 11.2).
4. So the sum of the charges of `S` is at most 2 (`Min.phi_DD_le`). But `S` has three convex
vertices, and
  each of them has a charge of at least 1 (`Min.false`). -/

@[expose] public section

noncomputable section

namespace VertexGuards

theorem nxt_self {I : Finset ℕ} {i : ℕ} (h : Nxt I i i) : ∀ l ∈ I, l = i := by
  intro l hl
  rcases h.2.2 with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact absurd h1 (lt_irrefl i)
  · exact le_antisymm (h1 l hl) (h2 l hl)

namespace Reg

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c x y : D} {k : ℕ}
  {X : Finset D} {κ : Gate D}

/-! ## 1. Every fragment without `d` is trivial -/

/-- **There is no smallest nontrivial fragment**: it is not a Z and it is inner, by Section 8;
so it is rigid by Proposition 9.2, and this contradicts `MinSide.cap_false` -/
theorem MinSide.false (h : MinSide r S d X x y κ) (M : Min r S d k) : False := by
  have hκ := h.not_jin M
  have hi := h.inner M hκ
  have h0 := h.minS
  rw [hκ] at h0
  obtain ⟨c₁, c₂, hr⟩ := h0.rigid M hi
  exact h.cap_false M hκ hi hr

/-- **Proposition 6.2**: every fragment that does not contain `d` is a single triangle -/
theorem Min.sides_cap (M : Min r S d k) (h : S.Side d X x y κ) : X.card = 3 :=
  M.all_caps (fun _ _ _ _ _ _ M' h' => h'.false M') (Or.inl .refl) h

/-! ## 2. No exceptions -/

/-- the fragments M_j of a hub `z` are trivial; they lie between two consecutive plain triangles
with the apex
`z` in the fan of `z`. For the fragment Q is not trivial, so it contains `d`, and the others do
not -/
theorem Min.inner_caps (M : Min r S d k) (z : V) (m : ℕ) (ρ : ℕ → D) (i j : ℕ) (R : S.Row z m ρ)
    (hv : 2 ≤ S.v0 z) (hn : Nxt (S.pst m ρ) i j) (hij : i < j) :
    (S.lobe ρ (S.pst m ρ) ∅ (ρ (i + 1))).card = 3 := by
  have C := R.cut M
  have W := M.chain R (by omega)
  obtain ⟨a, ha, hm⟩ := exists_last_post ⟨i, hn.1⟩
  obtain ⟨b, hb⟩ := exists_nxt ha
  have hba : b ≤ a := hm b hb.2.1
  have h1 : d ∈ S.lobe ρ (S.pst m ρ) ∅ (ρ (a + 1)) := by
    by_contra hd
    have H := Side.of_chain M R hv hb hd
    have h2 := (H.cap M (M.sides_cap H)).2.2.2.2.1
    rw [R.org_eq (W.nb a ha).2.1] at h2
    have h3 := (W.inn_iff M C hb).1 h2
    omega
  refine M.sides_cap (Side.of_chain M R hv hn fun hd => ?_)
  have h3 := W.eq_of_mem M C hn.1 ha hd h1
  have h4 := hm j hn.2.1
  omega

/-- **Lemma 11.1**: every loaded wall belongs to a trivial fragment M_j of a hub, and every
vertex is the apex of a plain triangle or the end of a loaded wall -/
theorem Min.no_free (M : Min r S d k) :
    (∀ q ∈ S.A, 0 < S.dm q → S.CapWish q) ∧ ∀ x ∈ S.A, ¬ S.Idle (S.org x) :=
  M.first_count_all fun z m ρ i j R hv hn hij => M.inner_caps z m ρ i j R hv hn hij

/-! ## 3. No critical pairs -/

/-- the target of a critical pair is the apex of a plain triangle -/
theorem Min.target_pos (M : Min r S d k) (f : S.FFlag d c ∨ S.DFlag d c) :
    1 ≤ S.v0 (S.target c) := by
  by_contra h0
  have hw := (M.flag_jn f).1
  exact M.no_free.2 _ (M.glued.pvA (hw.nbA)) (M.target_idle f (by omega))

/-- the wall `frt c` of the triangle beside the junction `J` is not loaded; Lemma 11.1 -/
theorem Min.frt_no_wish (M : Min r S d k) (hc : S.WT c) (hj : S.Jn (S.nb c)) :
    ¬ 0 < S.dm (S.frt c) := by
  intro hw
  have h := M.glued
  have hbA := hc.nbA
  have l1 := hj _ (pv_mem_tri (S := S) (x := S.nb c))
  have e1 : S.nx (S.frt c) = S.lk (S.pv (S.nb c)) := h.nx_pv l1.2.1
  have e2 : S.nx (S.lk (S.nx (S.frt c))) = S.nb c := by
    rw [e1, h.lk2 _ l1.1, h.nx_pv hbA]
  have hf : S.frt c ∈ S.A := h.pvA l1.2.1
  have h1 := (M.no_free.1 _ hf hw).2.1
  rw [e2] at h1
  exact h1.1.1.2 (hj _ mem_tri_self)

/-- **Lemma 11.2 for flippable pairs.** After the flip the target is a hub. The fragment on the
side of the new junction is not trivial, so it contains `d`. So the fragment on the other side is
trivial, and
its loaded wall is `frt c`, a contradiction -/
theorem Min.no_fflag (M : Min r S d k) (f : S.FFlag d c) : False := by
  have M' := f.min M
  have ht := f.turned M
  have hdm : (S.flip r (S.pv c)).dm = S.dm := rfl
  have hv := M.target_pos (Or.inl f)
  generalize S.flip r (S.pv c) = T at M' ht hdm
  have h' := M'.glued
  have hcA : c ∈ T.A := ht.wt.1.1.1
  obtain ⟨m, ρ, R⟩ := M'.exists_row (h'.pvA hcA)
  have ev : T.org (T.pv c) = S.target c := ht.apex
  have hv2 : 2 ≤ T.v0 (T.org (T.pv c)) := by
    rw [ev, ht.up]
    omega
  have C := R.cut M'
  have W := M'.chain R (by omega)
  obtain ⟨i, hi, ei⟩ := R.index (h'.pvA hcA) rfl
  have hiI : i ∈ T.pst m ρ := mem_pst.2 ⟨hi, by
    rw [ei, h'.nx_pv hcA]
    exact ht.wt.1⟩
  have hi1 := W.nb i hiI
  -- the fragment on the side of the junction contains `d`
  obtain ⟨j, hn⟩ := exists_nxt hiI
  have e1 : ρ (i + 1) = T.ob c := by
    rw [(R.step i hi1.2.1).2, ei]
    change T.lk (T.pv (T.pv c)) = T.lk (T.nx c)
    rw [h'.pv_pv hcA]
  have hd1 : d ∈ T.lobe ρ (T.pst m ρ) ∅ (ρ (i + 1)) := by
    by_contra hd
    have H := Side.of_chain M' R hv2 hn hd
    have hw := (H.cap M' (M'.sides_cap H)).2.2.1
    rw [e1] at hw
    exact hw.2 (ht.jn _ nx_mem_tri)
  -- the fragment on the other side is trivial
  obtain ⟨l, hl⟩ := exists_prv hiI
  have hli : l ≠ i := by
    intro e
    rw [e] at hl
    have h1 : (T.pst m ρ).card ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      rw [nxt_self hl a ha, nxt_self hl b hb]
    rw [R.v0_eq] at hv2
    omega
  have hd2 : d ∉ T.lobe ρ (T.pst m ρ) ∅ (ρ (l + 1)) := fun hd =>
    hli (W.eq_of_mem M' C hl.1 hiI hd hd1)
  have H := Side.of_chain M' R hv2 hl hd2
  obtain ⟨_, ey, _, hdm1, _, _⟩ := H.cap M' (M'.sides_cap H)
  -- its loaded wall is `frt c`
  have hs := R.step (i - 1) (by omega)
  have l1 : T.Link (T.pv (ρ (i - 1))) := hs.1
  have e2 : ρ i = T.lk (T.pv (ρ (i - 1))) := by
    have h1 := hs.2
    rw [show i - 1 + 1 = i by omega] at h1
    exact h1
  have e3 : T.nb c = T.pv (ρ (i - 1)) := by
    change T.lk (T.pv c) = _
    rw [← ei, e2, h'.lk2 _ l1.1]
  have hxA : ρ (l + 1) ∈ T.A := H.ts.1 H.x_mem.1
  have e4 : S.frt c = T.nx (ρ (l + 1)) := by
    rw [← ht.frt, e3, ey, h'.pv_pv hxA]
  refine M.frt_no_wish f.wt (f.jn M).1 ?_
  rw [← hdm, e4, hdm1]
  exact Nat.one_pos

/-- **Lemma 11.2 for reflex pairs.** The fragment Z contains the junction `J`, so it is not
trivial and contains `d`. So the fragment A is trivial, and its loaded wall is `frt c`, a
contradiction -/
theorem Min.no_dflag (M : Min r S d k) (f : S.DFlag d c) : False := by
  classical
  have h := M.glued
  have hv := M.target_pos (Or.inr f)
  have hbA := f.wt.nbA
  obtain ⟨m, ρ, R⟩ := M.exists_row (h.pvA hbA)
  have R : S.Row (S.target c) m ρ := R
  obtain ⟨j, hj, hjJ⟩ := f.wt.place M R
  have C := f.cut M R hj hjJ
  have W := f.windows M R hj hjJ
  have hjI : j ∈ insert j (S.pst m ρ) := Finset.mem_insert_self _ _
  have hne : ¬ Nxt (insert j (S.pst m ρ)) j j := by
    intro hs
    rw [R.v0_eq] at hv
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hv
    have e := nxt_self hs i (Finset.mem_insert_of_mem hi)
    rw [e] at hi
    exact f.not_pst M hjJ hi
  -- `d` lies in `Z`
  obtain ⟨l, hn⟩ := exists_nxt hjI
  have hl : l ≠ j := fun e => hne (e ▸ hn)
  have hd1 : d ∈ S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (j + 1)) := by
    by_contra hd
    have H := Side.of_flag_in M f R hj hjJ hn hl hd
    have h1 := (H.cap M.mir (M.mir.sides_cap H)).2.2.2.2.2
    rw [Gate.jins_jin] at h1
    omega
  -- `A` is trivial
  obtain ⟨i, hi⟩ := exists_prv hjI
  have hij : i ≠ j := fun e => hne (e ▸ hi)
  have hd2 : d ∉ S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (i + 1)) := fun hd =>
    hij (W.eq_of_mem M C hi.1 hjI hd hd1)
  have H := Side.of_flag_out M f R hj hjJ hi hij hd2
  obtain ⟨_, ey, _, hdm1, _, _⟩ := H.cap M (M.sides_cap H)
  have hxA : ρ (i + 1) ∈ S.A := H.ts.1 H.x_mem.1
  have e4 : S.frt c = S.nx (ρ (i + 1)) := by
    change S.pv (S.lk (S.pv (S.nb c))) = _
    rw [ey, h.pv_pv hxA]
  refine M.frt_no_wish f.wt f.jn ?_
  rw [e4, hdm1]
  exact Nat.one_pos

/-! ## 4. The count for all of `S` -/

/-- **Without critical pairs, φ(S) + r(S) is at most 2**: only the triangle of `d` contributes. If
it is not
reflex, it contributes at most one for each of its two links; if it is reflex, at most one for
each of its two
neighbors -/
theorem Min.phi_DD_le (M : Min r S d k) (h1 : ∀ c, ¬ S.FFlag d c ∧ ¬ S.mir.FFlag d c)
    (h2 : ∀ c, ¬ S.DFlag d c ∧ ¬ S.mir.DFlag d c) : S.phi S.A + S.DD S.A ≤ 2 := by
  classical
  have h := M.glued
  have jw : ∀ x, S.Jn x → ¬ S.HasWT x := by
    rintro x hj ⟨c, hc, hw⟩
    exact hw.1.1.2 (hj c hc)
  -- if the triangle of `d` is plain, it has only one wall
  have one : ∀ c c', c ∈ S.tri d → c' ∈ S.tri d → S.WT c → S.WT c' → c' = c := by
    intro c c' hc hc' w w'
    rw [← h.tri_eq M.hd hc] at hc'
    rcases mem_tri.1 hc' with e | e | e
    · exact e
    · rw [e] at w'
      exact absurd w.2.1 w'.1.1.2
    · rw [e] at w'
      exact absurd w.2.2 w'.1.1.2
  have k1 : ∀ y ∈ S.A, S.HasWT y → S.Flp y →
      ∃ c ∈ S.tri d, S.WT c ∧ (y = S.nx c ∨ y = S.pv c) := by
    rintro y hy ⟨c, hc, w⟩ f
    have hy' := h.mem_tri_symm hy hc
    have hyc : y ≠ c := by
      intro e
      rw [e] at f
      exact w.1.1.2 f.1
    have hy2 : y = S.nx c ∨ y = S.pv c := (mem_tri.1 hy').resolve_left hyc
    refine ⟨c, h.mem_tri_symm w.1.1.1 ?_, w, hy2⟩
    by_contra hd
    obtain ⟨t1, t2⟩ := M.turn_flag w hd
    rcases hy2 with e | e
    · rw [e] at f
      exact (h1 c).2 (t2 f)
    · rw [e] at f
      exact (h1 c).1 (t1 f)
  have k2 : ∀ c, S.Dou S.A c → S.HasWT (S.nb c) ∨ S.HasWT (S.ob c) → c ∈ S.tri d := by
    rintro c ⟨w, m1, m2, _, _⟩ hw
    refine h.mem_tri_symm w.1.1.1 ?_
    by_contra hd
    rcases M.two_marks w hd m1 m2 with f | f | ⟨⟨j1, _⟩, j2, _⟩
    · exact (h2 c).1 f
    · exact (h2 c).2 f
    · exact hw.elim (jw _ j1) (jw _ j2)
  by_cases hD : ∃ c ∈ S.tri d, S.WT c ∧ S.Mk (S.pv c) ∧ S.Mk (S.ob c)
  · obtain ⟨c, hc, w, m1, m2⟩ := hD
    have z1 : ∀ s : Finset D, (∀ y ∈ s, y ∈ S.A ∧ S.HasWT y ∧ S.Flp y) → s.card ≤ 0 := by
      intro s hs
      by_contra h0
      obtain ⟨y, hy⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero fun e => h0 (le_of_eq e))
      obtain ⟨a1, a2, f⟩ := hs y hy
      obtain ⟨c', hc', w', e⟩ := k1 y a1 a2 f
      rw [one c c' hc hc' w w'] at e
      rcases e with e | e
      · rw [e] at f
        exact f.2.2 m2
      · rw [e] at f
        exact f.2.1 m1
    have z2 : ∀ s : Finset D,
        (∀ c' ∈ s, S.Dou S.A c' ∧ (S.HasWT (S.nb c') ∨ S.HasWT (S.ob c'))) → s.card ≤ 1 := by
      intro s hs
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      obtain ⟨a1, a2⟩ := hs a ha
      obtain ⟨b1, b2⟩ := hs b hb
      exact one b a (k2 b b1 b2) (k2 a a1 a2) b1.1 a1.1
    have e1 : S.phi S.A ≤ 0 := z1 _ fun y hy => by
      obtain ⟨a1, a2, _, a3⟩ := Finset.mem_filter.1 hy
      exact ⟨a1, a2, a3⟩
    have e2 : S.DD S.A ≤ 1 + 1 := by
      refine add_le_add (z2 _ fun c' hc' => ?_) (z2 _ fun c' hc' => ?_)
      · obtain ⟨_, a1, a2⟩ := Finset.mem_filter.1 hc'
        exact ⟨a1, Or.inl a2⟩
      · obtain ⟨_, a1, a2⟩ := Finset.mem_filter.1 hc'
        exact ⟨a1, Or.inr a2⟩
    omega
  · have z1 : ∀ s : Finset D, (∀ y ∈ s, y ∈ S.A ∧ S.HasWT y ∧ S.Flp y) → s.card ≤ 2 := by
      intro s hs
      rcases Finset.eq_empty_or_nonempty s with e | ⟨y, hy⟩
      · rw [e, Finset.card_empty]
        omega
      · obtain ⟨a1, a2, f⟩ := hs y hy
        obtain ⟨c, hc, w, _⟩ := k1 y a1 a2 f
        have h3 : s ⊆ {S.nx c, S.pv c} := by
          intro y' hy'
          obtain ⟨b1, b2, f'⟩ := hs y' hy'
          obtain ⟨c', hc', w', e⟩ := k1 y' b1 b2 f'
          rw [one c c' hc hc' w w'] at e
          rw [Finset.mem_insert, Finset.mem_singleton]
          exact e
        exact (Finset.card_le_card h3).trans Finset.card_le_two
    have z2 : ∀ s : Finset D,
        (∀ c' ∈ s, S.Dou S.A c' ∧ (S.HasWT (S.nb c') ∨ S.HasWT (S.ob c'))) → s.card ≤ 0 := by
      intro s hs
      by_contra h0
      obtain ⟨c', hc'⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero fun e => h0 (le_of_eq e))
      obtain ⟨a1, a2⟩ := hs c' hc'
      exact hD ⟨c', k2 c' a1 a2, a1.1, a1.2.1, a1.2.2.1⟩
    have e1 : S.phi S.A ≤ 2 := z1 _ fun y hy => by
      obtain ⟨a1, a2, _, a3⟩ := Finset.mem_filter.1 hy
      exact ⟨a1, a2, a3⟩
    have e2 : S.DD S.A ≤ 0 + 0 := by
      refine add_le_add (z2 _ fun c' hc' => ?_) (z2 _ fun c' hc' => ?_)
      · obtain ⟨_, a1, a2⟩ := Finset.mem_filter.1 hc'
        exact ⟨a1, Or.inl a2⟩
      · obtain ⟨_, a1, a2⟩ := Finset.mem_filter.1 hc'
        exact ⟨a1, Or.inr a2⟩
    omega

/-- **There is no smallest counterexample**: `S` has three convex vertices, each of them has a
charge of at
least 1, and no charge is negative; but the sum of all charges is at most 2 -/
theorem Min.false (M : Min r S d k) : False := by
  classical
  have h := M.glued
  have hA := h.tset_A
  obtain ⟨ln, o, hP⟩ := M.ok
  obtain ⟨a, ha, b, hb, c, hc, n1, n2, n3, ta, tb, tc⟩ :=
    hP.convex3 fun x y hx hy e _ => M.exact x y hx hy e
  have hn : ∀ v, v ∈ S.names ln o → v ∈ S.nms S.A := by
    intro v hv
    obtain ⟨z, hz, _, e⟩ := mem_names.1 hv
    exact mem_nms.2 ⟨z, hz, e⟩
  have one : ∀ v, v ∈ S.names ln o → S.tot v < 1 → 1 ≤ S.net S.A v := fun v hv tv =>
    (M.net_convex hA (hn v hv) tv).2.2
  have hs := M.net_sum hA
  have e1 : (S.exits S.A).card = 0 := by
    rw [Finset.card_eq_zero]
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨_, h2, h3⟩ := mem_exits.1 hx
    exact h3 h2.2.1
  have e2 : S.lam S.A = 0 := by
    refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun x hx => ?_)
    obtain ⟨_, _, h2, h3⟩ := Finset.mem_filter.1 hx
    exact h3 h2.2.1
  have h3 := M.phi_DD_le (fun c => ⟨fun f => M.no_fflag f, fun f => M.mir.no_fflag f⟩)
    fun c => ⟨fun f => M.no_dflag f, fun f => M.mir.no_dflag f⟩
  have i1 : a ∉ ({b, c} : Finset V) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e)
    · exact n1 e
    · exact n2 e
  have i2 : b ∉ ({c} : Finset V) := by
    rw [Finset.mem_singleton]
    exact n3
  have h5 : ({a, b, c} : Finset V) ⊆ S.nms S.A := by
    intro v hv
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with e | e | e
    · rw [e]
      exact hn a ha
    · rw [e]
      exact hn b hb
    · rw [e]
      exact hn c hc
  have h6 : ∑ v ∈ ({a, b, c} : Finset V), S.net S.A v ≤ ∑ v ∈ S.nms S.A, S.net S.A v :=
    Finset.sum_le_sum_of_subset_of_nonneg h5 fun v _ _ => M.net_nonneg hA v
  rw [Finset.sum_insert i1, Finset.sum_insert i2, Finset.sum_singleton, hs, e1, e2] at h6
  have o1 := one a ha ta
  have o2 := one b hb tb
  have o3 := one c hc tc
  have h7 : (S.phi S.A : ℤ) + (S.DD S.A : ℤ) ≤ 2 := by exact_mod_cast h3
  push_cast at h6
  linarith

end Reg

/-- **Theorem 2.8**: for every complex `S`, every rule for the flips, and every root `d`,
allowed flips lead to a complex with a good set of at most `k` vertices, if the weight of `S` is
at most
`3 k + 2` -/
theorem K : KStatement := by
  by_contra hK
  obtain ⟨D, V, _, r, S, d, k, M⟩ := Reg.exists_min hK
  exact M.false

end VertexGuards

/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.NetDefs

/-! # Charges: no charge is negative, and the sum of all charges

`Min.net_nonneg` is Lemma 7.1, `Min.net_sum` is Lemma 7.2, and `Min.net_convex` is
equation (7.2). The definitions are in `NetDefs`. Sections 1 and 2 of this file are tools:
`num X P` is the number of darts in `X` with the property `P`, and `wtn x` is 1 if the triangle of
`x` is
plain, and 0 otherwise. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c s s' x y : D} {k : ℕ}
  {X : Finset D} {p v w : V} {j : ℕ} {A B : Finset V} {m i : ℕ} {ρ : ℕ → D}

/-! ## 1. Counting darts -/
section Num
variable {P Q T : D → Prop}

open Classical in
/-- the number of darts of `X` with the property `P` -/
def num (X : Finset D) (P : D → Prop) : ℕ := (X.filter fun y => P y).card

omit [DecidableEq D] in
/-- `num X P` is the number of darts of `X` with a property that agrees with `P` on `X` -/
theorem num_eq [DecidablePred T] (H : ∀ y ∈ X, T y ↔ P y) :
    (X.filter fun y => T y).card = num X P := by
  classical
  unfold num
  classical
  refine congrArg Finset.card ?_
  ext y
  constructor
  · intro hy
    obtain ⟨h1, h2⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨h1, (H y h1).1 h2⟩
  · intro hy
    obtain ⟨h1, h2⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨h1, (H y h1).2 h2⟩

omit [DecidableEq D] in
/-- the size of a set that is described by `P` -/
theorem num_set {N : Finset D} (H : ∀ y, y ∈ N ↔ y ∈ X ∧ P y) : N.card = num X P := by
  classical
  unfold num
  classical
  refine congrArg Finset.card ?_
  ext y
  rw [mem_filter]
  exact H y

omit [DecidableEq D] in
/-- if `T` means `P` or `Q`, and `P` and `Q` exclude each other, the numbers add up -/
theorem num_split (H : ∀ y ∈ X, T y ↔ P y ∨ Q y) (N : ∀ y ∈ X, P y → ¬ Q y) :
    num X T = num X P + num X Q := by
  classical
  unfold num
  classical
  have h1 : Disjoint (X.filter fun y => P y) (X.filter fun y => Q y) := by
    refine disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨h2, h3⟩ := mem_filter.1 hy
    exact N y h2 h3 (mem_filter.1 hy').2
  rw [← card_union_of_disjoint h1]
  refine congrArg Finset.card ?_
  ext y
  constructor
  · intro hy
    obtain ⟨h2, h3⟩ := mem_filter.1 hy
    rcases (H y h2).1 h3 with h4 | h4
    · exact mem_union_left _ (mem_filter.2 ⟨h2, h4⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨h2, h4⟩)
  · intro hy
    rcases mem_union.1 hy with h2 | h2
    · obtain ⟨h3, h4⟩ := mem_filter.1 h2
      exact mem_filter.2 ⟨h3, (H y h3).2 (Or.inl h4)⟩
    · obtain ⟨h3, h4⟩ := mem_filter.1 h2
      exact mem_filter.2 ⟨h3, (H y h3).2 (Or.inr h4)⟩

omit [DecidableEq D] in
/-- the darts with the property `P`, counted by their value under `f` -/
theorem sum_num (N : Finset V) (f : D → V) (H : ∀ y ∈ X, P y → f y ∈ N) :
    ∑ v ∈ N, num X (fun y => P y ∧ f y = v) = num X P := by
  classical
  have h1 : num X P = ∑ v ∈ N, ((X.filter fun y => P y).filter fun y => f y = v).card := by
    unfold num
    refine card_eq_sum_card_fiberwise fun y hy => ?_
    obtain ⟨h2, h3⟩ := mem_filter.1 (mem_coe.1 hy)
    exact mem_coe.2 (H y h2 h3)
  rw [h1]
  refine sum_congr rfl fun v _ => (num_set fun y => ?_).symm
  constructor
  · intro hy
    obtain ⟨h2, h4⟩ := mem_filter.1 hy
    obtain ⟨h2, h3⟩ := mem_filter.1 h2
    exact ⟨h2, h3, h4⟩
  · rintro ⟨h2, h3, h4⟩
    exact mem_filter.2 ⟨mem_filter.2 ⟨h2, h3⟩, h4⟩

omit [DecidableEq D] in
theorem num_nx (h : S.Glued) (hX : S.TSet X) : num X (fun y => P (S.nx y)) = num X P := by
  classical
  unfold num
  classical
  rw [card_filter, card_filter]
  exact h.sum_nx hX fun x => if P x then 1 else 0

omit [DecidableEq D] in
theorem num_pv (h : S.Glued) (hX : S.TSet X) : num X (fun y => P (S.pv y)) = num X P := by
  classical
  unfold num
  classical
  rw [card_filter, card_filter]
  exact h.sum_pv hX fun x => if P x then 1 else 0

end Num

/-! ## 2. Plain triangles in the fan of a vertex -/

open Classical in
/-- 1 if the triangle of `x` is plain, and 0 otherwise -/
def wtn (S : Reg D V) (x : D) : ℕ := if S.HasWT x then 1 else 0

theorem wtn_pos (h : S.HasWT x) : S.wtn x = 1 := by
  unfold wtn
  exact ite_eq_left h

theorem wtn_neg (h : ¬ S.HasWT x) : S.wtn x = 0 := by
  unfold wtn
  exact ite_eq_right h

theorem wtn_le : S.wtn x ≤ 1 := by
  by_cases h : S.HasWT x
  · exact (wtn_pos h).le
  · exact (wtn_neg h).le.trans (Nat.zero_le 1)

theorem Glued.hasWT_pv (h : S.Glued) (hx : x ∈ S.A) : S.HasWT (S.pv x) ↔ S.HasWT x := by
  unfold HasWT
  rw [h.tri_pv hx]

theorem Glued.wtn_pv (h : S.Glued) (hx : x ∈ S.A) : S.wtn (S.pv x) = S.wtn x := by
  by_cases c : S.HasWT x
  · rw [wtn_pos c, wtn_pos ((h.hasWT_pv hx).2 c)]
  · rw [wtn_neg c, wtn_neg fun c' => c ((h.hasWT_pv hx).1 c')]

theorem Row.wtn_lk (h : S.Glued) (R : S.Row v m ρ) (hi : i + 1 < m) :
    S.wtn (S.lk (ρ (i + 1))) = S.wtn (ρ i) := by
  rw [R.lk_succ h hi]
  exact h.wtn_pv (R.memA (by omega))

/-- A plain triangle in the fan of `v` is the first one and has its wall there, or the last one
and has its
wall there, or `v` is its apex -/
theorem Row.hasWT (h : S.Glued) (R : S.Row v m ρ) (hi : i < m) (hw : S.HasWT (ρ i)) :
    (i = 0 ∧ S.dm (ρ 0) = 0) ∨ (i = m - 1 ∧ S.dm (S.pv (ρ (m - 1))) = 0) ∨ S.WT (S.nx (ρ i)) := by
  obtain ⟨c, hc, hw⟩ := hw
  rcases mem_tri.1 hc with e | e | e
  · rw [e] at hw
    have h1 : i = 0 := (R.wall_iff h hi).1 hw.1.1
    have h2 : S.dm (ρ i) = 0 := hw.1.2
    rw [h1] at h2
    exact Or.inl ⟨h1, h2⟩
  · rw [e] at hw
    exact Or.inr (Or.inr hw)
  · rw [e] at hw
    have h1 : i = m - 1 := (R.wall_pv_iff hi).1 hw.1.1
    have h2 : S.dm (S.pv (ρ i)) = 0 := hw.1.2
    rw [h1] at h2
    exact Or.inr (Or.inl ⟨h1, h2⟩)

/-- a reflex plain triangle of `X` contributes to `Db` at its apex, once for each neighbor that is
plain -/
theorem Db_ge (hc : c ∈ X) (hD : S.Dou X c) :
    S.wtn (S.nb c) + S.wtn (S.ob c) ≤ S.Db X (S.apex c) := by
  unfold Db
  classical
  refine Nat.add_le_add ?_ ?_
  · by_cases h : S.HasWT (S.nb c)
    · rw [wtn_pos h]
      exact card_pos.2 ⟨c, mem_filter.2 ⟨hc, hD, rfl, h⟩⟩
    · rw [wtn_neg h]
      exact Nat.zero_le _
  · by_cases h : S.HasWT (S.ob c)
    · rw [wtn_pos h]
      exact card_pos.2 ⟨c, mem_filter.2 ⟨hc, hD, rfl, h⟩⟩
    · rw [wtn_neg h]
      exact Nat.zero_le _

/-- every vertex of `S` that is a vertex of a triangle of `X` gives at least one vertex of the
part `X` -/
theorem Min.cop_pos (M : Min r S d k) (hX : S.TSet X) (hv : v ∈ S.nms X) :
    1 ≤ (S.res X).cop v := by
  have h := M.glued
  obtain ⟨z, hz, ez⟩ := mem_nms.1 hv
  obtain ⟨m, ρ, R⟩ := M.exists_row (hX.1 hz)
  rw [ez] at R
  obtain ⟨l, hl, el⟩ := R.index (hX.1 hz) ez
  have hne : ((range m).filter fun i => ρ i ∈ X).Nonempty :=
    ⟨l, mem_filter.2 ⟨mem_range.2 hl, by rw [el]; exact hz⟩⟩
  obtain ⟨i, hi, hmin⟩ := exists_first_post hne
  obtain ⟨hi, hiX⟩ := mem_filter.1 hi
  have hi : i < m := mem_range.1 hi
  have hw : (S.res X).Wall (ρ i) := by
    refine (wall_res hX.1).2 ?_
    rcases Nat.eq_zero_or_pos i with e | e
    · have h1 : S.Wall (ρ i) := by
        rw [e]
        exact R.first
      exact Or.inl ⟨h1, hiX⟩
    · obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
      refine Or.inr (mem_exits.2 ⟨hiX, R.link_succ h hi, ?_⟩)
      rw [R.lk_succ h hi]
      intro h7
      have h8 : S.nx (S.pv (ρ a)) ∈ X := hX.2 _ h7
      rw [h.nx_pv (R.memA (by omega))] at h8
      have h9 := hmin a (mem_filter.2 ⟨mem_range.2 (by omega), h8⟩)
      omega
  unfold cop
  classical
  exact card_pos.2 ⟨ρ i, mem_filter.2 ⟨mem_W.2 hw, R.org_eq hi⟩⟩

/-- if a link inside `X` is reflex at its end `org s`, then the angle of `X` at this vertex is at
least 180
degrees -/
theorem Min.mk_tot (M : Min r S d k) (hX : S.TSet X) (h1 : S.Mk s) (hs : s ∈ X) (hl : S.lk s ∈ X) :
    1 ≤ (S.res X).tot (S.org s) := by
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have hne : s ≠ S.nx (S.lk s) := by
    intro e
    have h3 : S.pv (S.nx (S.lk s)) = S.lk s := h.pv_nx h1.1.2.1
    rw [← e] at h3
    refine hP.lk_not_mem_tri' h1.1.1 mem_tri_self h1.1 ?_
    rw [← h3]
    exact pv_mem_tri
  have h2 : S.nx (S.lk s) ∈ X := hX.2 _ hl
  have h3 : S.org (S.nx (S.lk s)) = S.org s := h.org_back h1.1
  have h4 : ∑ x ∈ ({s, S.nx (S.lk s)} : Finset D), S.ang x ≤ (S.res X).tot (S.org s) := by
    rw [tot_outs]
    refine sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q hq _ => ?_
    · rcases mem_insert.1 hq with e | e
      · rw [e]
        exact mem_outs.2 ⟨hs, rfl⟩
      · rw [mem_singleton.1 e]
        exact mem_outs.2 ⟨h2, h3⟩
    · exact (hP.pos q (hX.1 (mem_outs.1 hq).1)).le
  rw [sum_pair hne] at h4
  exact le_trans h1.2 h4

/-! ## 3. Links that are reflex at a vertex -/

/-- two links that are reflex at the same vertex are sides of one triangle; equation (2.2) -/
theorem Min.marks_two (M : Min r S d k) (h1 : S.Mk s) (h2 : S.Mk s') (e : S.org s = S.org s')
    (hne : s ≠ s') : s' = S.rot s ∨ s = S.rot s' := by
  obtain ⟨m, ρ, R⟩ := M.exists_row h1.1.1
  obtain ⟨i, hi, ei⟩ := R.index h1.1.1 rfl
  obtain ⟨j, hj, ej⟩ := R.index h2.1.1 e.symm
  have a1 : S.Mk (ρ i) := by rw [ei]; exact h1
  have a2 : S.Mk (ρ j) := by rw [ej]; exact h2
  rcases Nat.lt_trichotomy i j with h3 | h3 | h3
  · have h4 : j = i + 1 := M.row_marks R h3 hj a1 a2
    have h5 : ρ (i + 1) = S.rot (ρ i) := (R.step i (by omega)).2
    rw [← h4, ei, ej] at h5
    exact Or.inl h5
  · rw [h3, ej] at ei
    exact absurd ei.symm hne
  · have h4 : i = j + 1 := M.row_marks R h3 hi a2 a1
    have h5 : ρ (j + 1) = S.rot (ρ j) := (R.step j (by omega)).2
    rw [← h4, ei, ej] at h5
    exact Or.inr h5

/-- at most two links are reflex at the same vertex; equation (2.2) -/
theorem Min.marks_three (M : Min r S d k) {s₁ s₂ s₃ : D} (h1 : S.Mk s₁) (h2 : S.Mk s₂)
    (h3 : S.Mk s₃) (e : S.org s₁ = S.org s₂) (e' : S.org s₁ = S.org s₃) (n1 : s₁ ≠ s₂)
    (n2 : s₁ ≠ s₃) (n3 : s₂ ≠ s₃) : False := by
  obtain ⟨m, ρ, R⟩ := M.exists_row h1.1.1
  obtain ⟨a, ha, ea⟩ := R.index h1.1.1 rfl
  obtain ⟨b, hb, eb⟩ := R.index h2.1.1 e.symm
  obtain ⟨c, hc, ec⟩ := R.index h3.1.1 e'.symm
  have a1 : S.Mk (ρ a) := by rw [ea]; exact h1
  have a2 : S.Mk (ρ b) := by rw [eb]; exact h2
  have a3 : S.Mk (ρ c) := by rw [ec]; exact h3
  have key : ∀ i j, i < m → j < m → S.Mk (ρ i) → S.Mk (ρ j) → i = j ∨ j = i + 1 ∨ i = j + 1 := by
    intro i j hi hj b1 b2
    rcases Nat.lt_trichotomy i j with h3 | h3 | h3
    · exact Or.inr (Or.inl (M.row_marks R h3 hj b1 b2))
    · exact Or.inl h3
    · exact Or.inr (Or.inr (M.row_marks R h3 hi b2 b1))
  have m1 : a ≠ b := fun h => n1 (by rw [← ea, ← eb, h])
  have m2 : a ≠ c := fun h => n2 (by rw [← ea, ← ec, h])
  have m3 : b ≠ c := fun h => n3 (by rw [← eb, ← ec, h])
  have k1 := key a b ha hb a1 a2
  have k2 := key a c ha hc a1 a3
  have k3 := key b c hb hc a2 a3
  omega

/-- `U` in two parts: the darts that are reflex where they start, and those that are reflex where
they end -/
theorem Min.U_num (M : Min r S d k) (hX : S.TSet X) (v : V) :
    S.U X v = num X (fun y => (S.HasWT y ∧ S.lk y ∈ X ∧ S.Mk y) ∧ S.org y = v) +
      num X (fun y => (S.HasWT y ∧ S.lk y ∈ X ∧ S.Mk (S.lk y)) ∧ S.dst y = v) := by
  unfold U
  classical
  refine (num_eq (P := fun y => S.HasWT y ∧ S.lk y ∈ X ∧
    ((S.Mk y ∧ S.org y = v) ∨ (S.Mk (S.lk y) ∧ S.dst y = v))) fun _ _ => Iff.rfl).trans ?_
  refine num_split (fun y _ => ?_) fun y hy h1 h2 => ?_
  · constructor
    · rintro ⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
      · exact Or.inl ⟨⟨h1, h2, h3⟩, h4⟩
      · exact Or.inr ⟨⟨h1, h2, h3⟩, h4⟩
    · rintro (⟨⟨h1, h2, h3⟩, h4⟩ | ⟨⟨h1, h2, h3⟩, h4⟩)
      · exact ⟨h1, h2, Or.inl ⟨h3, h4⟩⟩
      · exact ⟨h1, h2, Or.inr ⟨h3, h4⟩⟩
  · exact M.ends_ne (hX.1 hy) (h1.2.trans h2.2.symm)

open Classical in
/-- **`U`, link by link**: every link inside `X` that is reflex at `v` counts once for each of its
two
triangles that is plain. Here `s` is the dart of the link that starts at `v` -/
theorem Min.U_eq (M : Min r S d k) (hX : S.TSet X) (v : V) :
    S.U X v = ∑ s ∈ X.filter (fun s => S.lk s ∈ X ∧ S.Mk s ∧ S.org s = v),
      ((if S.HasWT s then 1 else 0) + if S.HasWT (S.lk s) then 1 else 0) := by
  have h := M.glued
  obtain ⟨N, hN⟩ : ∃ N, N = X.filter (fun s => S.lk s ∈ X ∧ S.Mk s ∧ S.org s = v) := ⟨_, rfl⟩
  have mN : ∀ s, s ∈ N ↔ s ∈ X ∧ S.lk s ∈ X ∧ S.Mk s ∧ S.org s = v := fun s => by
    rw [hN]
    exact mem_filter
  have e0 : ∑ s ∈ N, ((if S.HasWT s then 1 else 0) + if S.HasWT (S.lk s) then 1 else 0) =
      (N.filter fun s => S.HasWT s).card + (N.filter fun s => S.HasWT (S.lk s)).card := by
    rw [sum_add_distrib, card_filter, card_filter]
  have e1 : num X (fun y => (S.HasWT y ∧ S.lk y ∈ X ∧ S.Mk y) ∧ S.org y = v) =
      (N.filter fun s => S.HasWT s).card := by
    refine (num_set fun y => ?_).symm
    constructor
    · intro hy
      obtain ⟨h1, h2⟩ := mem_filter.1 hy
      obtain ⟨h1, h3, h4, h5⟩ := (mN y).1 h1
      exact ⟨h1, ⟨h2, h3, h4⟩, h5⟩
    · rintro ⟨h1, ⟨h2, h3, h4⟩, h5⟩
      exact mem_filter.2 ⟨(mN y).2 ⟨h1, h3, h4, h5⟩, h2⟩
  have i1 : ∀ a ∈ N.filter (fun s => S.HasWT (S.lk s)), ∀ b ∈ N.filter (fun s => S.HasWT (S.lk s)),
      S.lk a = S.lk b → a = b := by
    intro a ha b hb e
    exact h.lk_inj (hX.1 ((mN a).1 (mem_filter.1 ha).1).1) (hX.1 ((mN b).1 (mem_filter.1 hb).1).1) e
  have i2 : ((N.filter fun s => S.HasWT (S.lk s)).image S.lk).card =
      (N.filter fun s => S.HasWT (S.lk s)).card :=
    card_image_of_injOn fun a ha b hb e => i1 a (mem_coe.1 ha) b (mem_coe.1 hb) e
  have e2 : num X (fun y => (S.HasWT y ∧ S.lk y ∈ X ∧ S.Mk (S.lk y)) ∧ S.dst y = v) =
      (N.filter fun s => S.HasWT (S.lk s)).card := by
    rw [← i2]
    refine (num_set fun y => Iff.symm ?_).symm
    constructor
    · rintro ⟨h1, ⟨h2, h3, h4⟩, h5⟩
      have b1 : S.lk (S.lk y) = y := h.lk2 y (hX.1 h1)
      have b2 : S.Link y := (h.link_lk (hX.1 h1)).1 h4.1
      refine mem_image.2 ⟨S.lk y, mem_filter.2 ⟨(mN _).2 ⟨h3, ?_, h4, ?_⟩, ?_⟩, b1⟩
      · rw [b1]
        exact h1
      · rw [h.org_lk b2]
        exact h5
      · rw [b1]
        exact h2
    · intro hy
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hy
      obtain ⟨h1, h2⟩ := mem_filter.1 hs
      obtain ⟨h1, h3, h4, h5⟩ := (mN s).1 h1
      have b1 : S.lk (S.lk s) = s := h.lk2 s (hX.1 h1)
      refine ⟨h3, ⟨h2, ?_, ?_⟩, ?_⟩
      · rw [b1]
        exact h1
      · rw [b1]
        exact h4
      · rw [h.dst_lk h4.1]
        exact h5
  rw [← hN, e0, M.U_num hX v, e1, e2]

/-! ## 4. The sum -/

/-- at both ends of a loaded wall of `X`, `E` is 1; see Proposition 5.3(a) -/
theorem Min.E_eq (M : Min r S d k) (hX : S.TSet X) {q : D} (hq : q ∈ X) (hw : 0 < S.dm q) :
    S.E X (S.org q) = 1 ∧ S.E X (S.dst q) = 1 := by
  have h := M.glued
  have hqA := hX.1 hq
  have wq : S.Wall q := ⟨hqA, h.dmW q hqA hw⟩
  have key : ∀ v, (S.org q = v ∨ S.dst q = v) → S.E X v = 1 := by
    intro v hv
    unfold E
    classical
    refine card_eq_one.2 ⟨q, ?_⟩
    ext a
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have haA := hX.1 h1
      have wa : S.Wall a := ⟨haA, h.dmW a haA h2⟩
      rcases hv with hv | hv
      · rcases h3 with h3 | h3
        · exact M.exact a q wa wq (h3.trans hv.symm)
        · exact (M.one_wish' hqA haA hw h2 (hv.trans h3.symm)).elim
      · rcases h3 with h3 | h3
        · exact (M.one_wish' haA hqA h2 hw (h3.trans hv.symm)).elim
        · exact M.exact_dst wa wq (h3.trans hv.symm)
    · intro e
      rw [e]
      exact ⟨hq, hw, hv⟩
  exact ⟨key _ (Or.inl rfl), key _ (Or.inr rfl)⟩

omit [DecidableEq D] in
/-- if `E` is positive at `v`, a loaded wall of `X` ends at `v` -/
theorem exists_of_E (h : 0 < S.E X v) : ∃ q ∈ X, 0 < S.dm q ∧ (S.org q = v ∨ S.dst q = v) := by
  classical
  unfold E at h
  classical
  obtain ⟨q, hq⟩ := card_pos.1 h
  obtain ⟨h1, h2⟩ := mem_filter.1 hq
  exact ⟨q, h1, h2⟩

theorem Min.E_le (M : Min r S d k) (hX : S.TSet X) (v : V) : S.E X v ≤ 1 := by
  rcases Nat.eq_zero_or_pos (S.E X v) with h0 | h0
  · omega
  · obtain ⟨q, h1, h2, h3⟩ := exists_of_E h0
    obtain ⟨h4, h5⟩ := M.E_eq hX h1 h2
    rcases h3 with h3 | h3
    · rw [h3] at h4
      omega
    · rw [h3] at h5
      omega

omit [DecidableEq D] in
/-- if no loaded wall ends at `v`, then `E` is 0 -/
theorem E_bare (hX : S.TSet X) (h : S.Bare v) : S.E X v = 0 := by
  classical
  rcases Nat.eq_zero_or_pos (S.E X v) with h0 | h0
  · exact h0
  · obtain ⟨q, h1, h2, h3⟩ := exists_of_E h0
    have h4 : S.dm q = 0 := h q (hX.1 h1) h3
    omega

/-- **No charge is negative** (Lemma 7.1), written with natural numbers -/
theorem Min.net_le (M : Min r S d k) (hX : S.TSet X) (v : V) :
    S.U X v + S.E X v ≤ 2 * (S.res X).cop v + S.Db X v := by
  classical
  have h := M.glued
  have hE := M.E_le hX v
  obtain ⟨N, hN⟩ : ∃ N, N = X.filter (fun s => S.lk s ∈ X ∧ S.Mk s ∧ S.org s = v) := ⟨_, rfl⟩
  have mN : ∀ s, s ∈ N ↔ s ∈ X ∧ S.lk s ∈ X ∧ S.Mk s ∧ S.org s = v := fun s => by
    rw [hN]
    exact mem_filter
  have hU : S.U X v = ∑ s ∈ N, (S.wtn s + S.wtn (S.lk s)) := by
    rw [M.U_eq hX v, hN]
    unfold wtn
    rfl
  by_cases hv : v ∈ S.nms X
  swap
  · -- `v` is not a vertex of `X`
    have u0 : S.U X v = 0 := by
      rw [hU]
      refine sum_eq_zero fun s hs => ?_
      obtain ⟨a1, _, _, a4⟩ := (mN s).1 hs
      exact (hv (mem_nms.2 ⟨s, a1, a4⟩)).elim
    have e0 : S.E X v = 0 := by
      rcases Nat.eq_zero_or_pos (S.E X v) with h0 | h0
      · exact h0
      · obtain ⟨q, h1, _, h3⟩ := exists_of_E h0
        rcases h3 with h3 | h3
        · exact (hv (mem_nms.2 ⟨q, h1, h3⟩)).elim
        · exact (hv (mem_nms.2 ⟨S.nx q, hX.2 q h1, h3⟩)).elim
    omega
  have hcop := M.cop_pos hX hv
  obtain ⟨z, hz, ez⟩ := mem_nms.1 hv
  obtain ⟨m, ρ, R⟩ := M.exists_row (hX.1 hz)
  rw [ez] at R
  -- no loaded wall ends at the apex of a plain triangle
  have hv0 : ∀ i < m, S.WT (S.nx (ρ i)) → S.E X v = 0 := by
    intro i hi hw
    have h1 : 1 ≤ S.v0 (S.org (ρ i)) := v0_pos (R.memA hi) hw.1
    rw [R.org_eq hi] at h1
    exact E_bare hX (M.bare h1)
  -- plain triangles at both ends of the fan: no loaded wall ends at `v`, either
  have both : ∀ a b, a + 1 < m → b < m → 0 < b → S.HasWT (ρ a) → S.HasWT (ρ b) → S.E X v = 0 := by
    intro a b ha hb hb0 ca cb
    have ha' : a < m := by omega
    rcases R.hasWT h ha' ca with c1 | c1 | c1
    · rcases R.hasWT h hb cb with c2 | c2 | c2
      · exfalso
        omega
      · exact E_bare hX ((R.bare M).2 ⟨c1.2, c2.2⟩)
      · exact hv0 b hb c2
    · exfalso
      omega
    · exact hv0 a ha' c1
  have le2 : ∀ a b, ¬ (S.HasWT (ρ a) ∧ S.HasWT (ρ b)) → S.wtn (ρ a) + S.wtn (ρ b) ≤ 1 := by
    intro a b hab
    have w1 : S.wtn (ρ a) ≤ 1 := wtn_le
    have w2 : S.wtn (ρ b) ≤ 1 := wtn_le
    by_cases c3 : S.HasWT (ρ a)
    · have w3 : S.wtn (ρ b) = 0 := wtn_neg fun c4 => hab ⟨c3, c4⟩
      omega
    · have w3 : S.wtn (ρ a) = 0 := wtn_neg c3
      omega
  have idx : ∀ s ∈ N, ∃ i, i + 1 < m ∧ ρ (i + 1) = s := by
    intro s hs
    obtain ⟨a1, a2, a3, a4⟩ := (mN s).1 hs
    obtain ⟨i, hi, e⟩ := R.index (hX.1 a1) a4
    have h0 : i ≠ 0 := fun h0 => by
      have a5 := a3.1
      rw [← e, h0] at a5
      exact R.first.2 a5
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    exact ⟨n, hi, e⟩
  by_cases c0 : N = ∅
  · rw [c0, sum_empty] at hU
    omega
  obtain ⟨s, hs⟩ := nonempty_of_ne_empty c0
  obtain ⟨i, hi, ei⟩ := idx s hs
  by_cases c1 : ∃ t ∈ N, t ≠ s
  · -- two links are reflex at `v`; their common triangle is that of `ρ (i + 1)`
    have two : ∀ i j, i + 1 < m → j + 1 < m → ρ (i + 1) ∈ N → ρ (j + 1) ∈ N → i < j →
        S.U X v + S.E X v ≤ 2 * (S.res X).cop v + S.Db X v := by
      intro i j hi hj hiN hjN hij
      obtain ⟨a1, a2, a3, a4⟩ := (mN _).1 hiN
      obtain ⟨b1, b2, b3, b4⟩ := (mN _).1 hjN
      have e : j + 1 = i + 1 + 1 := M.row_marks R (by omega) hj a3 b3
      obtain rfl : j = i + 1 := by omega
      have ne : ρ (i + 1) ≠ ρ (i + 1 + 1) := fun e => by
        have := R.index_inj hi hj e
        omega
      have eN : N = {ρ (i + 1), ρ (i + 1 + 1)} := by
        refine Subset.antisymm (fun t ht => ?_)
          (insert_subset hiN (singleton_subset_iff.2 hjN))
        by_contra hc
        rw [mem_insert, mem_singleton, not_or] at hc
        obtain ⟨c1, c2, c3, c4⟩ := (mN t).1 ht
        exact M.marks_three a3 b3 c3 (a4.trans b4.symm) (a4.trans c4.symm) ne
          (fun e => hc.1 e.symm) fun e => hc.2 e.symm
      have hU2 : S.U X v = S.wtn (ρ (i + 1)) + S.wtn (ρ i) +
          (S.wtn (ρ (i + 1 + 1)) + S.wtn (ρ (i + 1))) := by
        rw [hU, eN, sum_pair ne, R.wtn_lk h hi, R.wtn_lk h hj]
      have w0 : S.wtn (ρ (i + 1)) ≤ 1 := wtn_le
      by_cases c : S.HasWT (ρ (i + 1))
      · have hW : S.WT (S.nx (ρ (i + 1))) := by
          rcases R.hasWT h hi c with c2 | c2 | c2
          · exfalso
            omega
          · exfalso
            omega
          · exact c2
        have e0 : S.E X v = 0 := hv0 _ hi hW
        have p1 : S.pv (S.nx (ρ (i + 1))) = ρ (i + 1) := h.pv_nx (R.memA hi)
        have n1 : S.nb (S.nx (ρ (i + 1))) = S.lk (ρ (i + 1)) := by
          unfold nb
          rw [p1]
        have n2 : S.ob (S.nx (ρ (i + 1))) = ρ (i + 1 + 1) := (R.succ hj).symm
        have n3 : S.apex (S.nx (ρ (i + 1))) = v := by
          unfold apex
          rw [p1, R.org_eq hi]
        have hD : S.Dou X (S.nx (ρ (i + 1))) := by
          refine ⟨hW, ?_, ?_, ?_, ?_⟩
          · rw [p1]
            exact a3
          · rw [n2]
            exact b3
          · rw [n1]
            exact a2
          · rw [n2]
            exact b1
        have g := Db_ge (hX.2 _ a1) hD
        rw [n1, n2, n3, R.wtn_lk h hi] at g
        omega
      · have w1 : S.wtn (ρ (i + 1)) = 0 := wtn_neg c
        by_cases c2 : S.HasWT (ρ i) ∧ S.HasWT (ρ (i + 1 + 1))
        · have e0 := both i (i + 1 + 1) (by omega) hj (by omega) c2.1 c2.2
          have w2 : S.wtn (ρ i) ≤ 1 := wtn_le
          have w3 : S.wtn (ρ (i + 1 + 1)) ≤ 1 := wtn_le
          omega
        · have := le2 _ _ c2
          omega
    obtain ⟨t, ht, hts⟩ := c1
    obtain ⟨j, hj, ej⟩ := idx t ht
    have hsN : ρ (i + 1) ∈ N := by
      rw [ei]
      exact hs
    have htN : ρ (j + 1) ∈ N := by
      rw [ej]
      exact ht
    rcases Nat.lt_trichotomy i j with c | c | c
    · exact two i j hi hj hsN htN c
    · refine (hts ?_).elim
      rw [← ei, ← ej, c]
    · exact two j i hj hi htN hsN c
  · -- one link is reflex at `v`
    have c2 : ∀ t ∈ N, t = s := fun t ht => by
      by_contra hc
      exact c1 ⟨t, ht, hc⟩
    have e1 : N = {s} := eq_singleton_iff_unique_mem.2 ⟨hs, c2⟩
    have hU2 : S.U X v = S.wtn (ρ (i + 1)) + S.wtn (ρ i) := by
      rw [hU, e1, sum_singleton, ← ei, R.wtn_lk h hi]
    by_cases c3 : S.HasWT (ρ i) ∧ S.HasWT (ρ (i + 1))
    · have e0 := both i (i + 1) hi hi (by omega) c3.1 c3.2
      have w2 : S.wtn (ρ i) ≤ 1 := wtn_le
      have w3 : S.wtn (ρ (i + 1)) ≤ 1 := wtn_le
      omega
    · have := le2 _ _ c3
      omega

/-- **No charge is negative** (Lemma 7.1) -/
theorem Min.net_nonneg (M : Min r S d k) (hX : S.TSet X) (v : V) : 0 ≤ S.net X v := by
  have h1 := M.net_le hX v
  unfold net
  omega

/-! ### The numbers in the sum -/

/-- the triangle of a wall without a demand is plain: its two other sides are links -/
theorem Min.wt_of_post (M : Min r S d k) (hc : S.Post c) : S.WT c := ⟨hc, M.links_of_wall hc.1⟩

/-- every plain triangle has two links -/
theorem Min.num_links (M : Min r S d k) (hX : S.TSet X) :
    num X (fun y => S.HasWT y ∧ S.Link y) = 2 * num X S.Post := by
  have h := M.glued
  have h1 : num X (fun y => S.HasWT y ∧ S.Link y) =
      num X (fun y => S.Post (S.pv y)) + num X (fun y => S.Post (S.nx y)) := by
    refine num_split (fun y hy => ?_) fun y hy h1 h2 => ?_
    · have hyA := hX.1 hy
      constructor
      · rintro ⟨⟨c, hc, hw⟩, hl⟩
        rcases mem_tri.1 hc with e | e | e
        · rw [e] at hw
          exact (hw.1.1.2 hl).elim
        · rw [e] at hw
          exact Or.inr hw.1
        · rw [e] at hw
          exact Or.inl hw.1
      · rintro (h1 | h1)
        · have hw := M.wt_of_post h1
          have h2 := hw.2.1
          rw [h.nx_pv hyA] at h2
          exact ⟨⟨_, pv_mem_tri, hw⟩, h2⟩
        · have hw := M.wt_of_post h1
          have h2 := hw.2.2
          rw [h.pv_nx hyA] at h2
          exact ⟨⟨_, nx_mem_tri, hw⟩, h2⟩
    · have h3 := (M.links_of_wall h1.1).2
      rw [h.pv_pv (hX.1 hy)] at h3
      exact h2.1.2 h3
  have h2 : num X (fun y => S.Post (S.pv y)) = num X S.Post := num_pv (P := S.Post) h hX
  have h3 : num X (fun y => S.Post (S.nx y)) = num X S.Post := num_nx (P := S.Post) h hX
  omega

/-- a link of a plain triangle in `X` is reflex at exactly one end, or flippable, or leads out of
`X` -/
theorem Min.num_cases (M : Min r S d k) (hX : S.TSet X) :
    num X (fun y => S.HasWT y ∧ S.Link y) =
      num X (fun y => S.HasWT y ∧ S.lk y ∈ X ∧ S.Mk y) +
        num X (fun y => S.HasWT y ∧ S.lk y ∈ X ∧ S.Mk (S.lk y)) + S.phi X + S.lam X := by
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have e1 : S.phi X = num X (fun y => S.HasWT y ∧ S.lk y ∈ X ∧ S.Flp y) := by
    unfold phi
    classical
    exact num_eq fun _ _ => Iff.rfl
  have e2 : S.lam X = num X (fun y => S.HasWT y ∧ S.Link y ∧ S.lk y ∉ X) := by
    unfold lam
    classical
    exact num_eq fun _ _ => Iff.rfl
  have a1 : num X (fun y => S.HasWT y ∧ S.Link y) =
      num X (fun y => S.HasWT y ∧ S.Link y ∧ S.lk y ∈ X) +
        num X (fun y => S.HasWT y ∧ S.Link y ∧ S.lk y ∉ X) := by
    refine num_split (fun y _ => ?_) fun y _ h1 h2 => h2.2.2 h1.2.2
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : S.lk y ∈ X
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr ⟨h1, h2, h3⟩
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
  have a2 : num X (fun y => S.HasWT y ∧ S.Link y ∧ S.lk y ∈ X) =
      num X (fun y => S.HasWT y ∧ S.lk y ∈ X ∧ (S.Mk y ∨ S.Mk (S.lk y))) +
        num X (fun y => S.HasWT y ∧ S.lk y ∈ X ∧ S.Flp y) := by
    refine num_split (fun y hy => ?_) fun y _ h1 h2 => ?_
    · constructor
      · rintro ⟨h1, h2, h3⟩
        rcases mk_cases hP h2 with c | c | c
        · exact Or.inr ⟨h1, h3, c.1⟩
        · exact Or.inl ⟨h1, h3, Or.inl c.1⟩
        · exact Or.inl ⟨h1, h3, Or.inr c.2.1⟩
      · rintro (⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨h1, h3.1, h2⟩
        · exact ⟨h1, (h.link_lk (hX.1 hy)).1 h3.1, h2⟩
        · exact ⟨h1, h3.1, h2⟩
    · exact h1.2.2.elim h2.2.2.2.1 h2.2.2.2.2
  have a3 : num X (fun y => S.HasWT y ∧ S.lk y ∈ X ∧ (S.Mk y ∨ S.Mk (S.lk y))) =
      num X (fun y => S.HasWT y ∧ S.lk y ∈ X ∧ S.Mk y) +
        num X (fun y => S.HasWT y ∧ S.lk y ∈ X ∧ S.Mk (S.lk y)) := by
    refine num_split (fun y _ => ?_) fun y _ h1 h2 => ?_
    · constructor
      · rintro ⟨h1, h2, h3 | h3⟩
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact Or.inr ⟨h1, h2, h3⟩
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨h1, h2, Or.inl h3⟩
        · exact ⟨h1, h2, Or.inr h3⟩
    · rcases mk_cases hP h1.2.2.1 with c | c | c
      · exact c.2.1 h1.2.2
      · exact c.2.1 h2.2.2
      · exact c.1 h1.2.2
  omega

omit [DecidableEq D] in
theorem org_nms (hy : y ∈ X) : S.org y ∈ S.nms X := mem_nms.2 ⟨y, hy, rfl⟩

theorem Min.sum_U (M : Min r S d k) (hX : S.TSet X) :
    ∑ v ∈ S.nms X, S.U X v = num X (fun y => S.HasWT y ∧ S.lk y ∈ X ∧ S.Mk y) +
      num X (fun y => S.HasWT y ∧ S.lk y ∈ X ∧ S.Mk (S.lk y)) := by
  rw [sum_congr rfl fun v _ => M.U_num hX v, sum_add_distrib]
  have h1 : ∑ v ∈ S.nms X, num X (fun y => (S.HasWT y ∧ S.lk y ∈ X ∧ S.Mk y) ∧ S.org y = v) =
      num X (fun y => S.HasWT y ∧ S.lk y ∈ X ∧ S.Mk y) :=
    sum_num (P := fun y => S.HasWT y ∧ S.lk y ∈ X ∧ S.Mk y) (S.nms X) S.org
      fun y hy _ => org_nms hy
  have h2 : ∑ v ∈ S.nms X,
      num X (fun y => (S.HasWT y ∧ S.lk y ∈ X ∧ S.Mk (S.lk y)) ∧ S.dst y = v) =
      num X (fun y => S.HasWT y ∧ S.lk y ∈ X ∧ S.Mk (S.lk y)) :=
    sum_num (P := fun y => S.HasWT y ∧ S.lk y ∈ X ∧ S.Mk (S.lk y)) (S.nms X) S.dst
      fun y hy _ => org_nms (hX.2 y hy)
  rw [h1, h2]

theorem Min.sum_E (M : Min r S d k) (hX : S.TSet X) :
    ∑ v ∈ S.nms X, S.E X v = 2 * num X (fun q => 0 < S.dm q) := by
  have h0 : ∀ v, S.E X v = num X (fun q => 0 < S.dm q ∧ S.org q = v) +
      num X (fun q => 0 < S.dm q ∧ S.dst q = v) := by
    intro v
    unfold E
    classical
    refine (num_eq (P := fun q => 0 < S.dm q ∧ (S.org q = v ∨ S.dst q = v))
      fun _ _ => Iff.rfl).trans ?_
    refine num_split (fun y _ => and_or_left) fun y hy h1 h2 => ?_
    exact M.ends_ne (hX.1 hy) (h1.2.trans h2.2.symm)
  rw [sum_congr rfl fun v _ => h0 v, sum_add_distrib]
  have h1 : ∑ v ∈ S.nms X, num X (fun q => 0 < S.dm q ∧ S.org q = v) =
      num X (fun q => 0 < S.dm q) :=
    sum_num (P := fun q => 0 < S.dm q) (S.nms X) S.org fun y hy _ => org_nms hy
  have h2 : ∑ v ∈ S.nms X, num X (fun q => 0 < S.dm q ∧ S.dst q = v) =
      num X (fun q => 0 < S.dm q) :=
    sum_num (P := fun q => 0 < S.dm q) (S.nms X) S.dst fun y hy _ => org_nms (hX.2 y hy)
  rw [h1, h2]
  omega

theorem sum_Db (hX : S.TSet X) : ∑ v ∈ S.nms X, S.Db X v = S.DD X := by
  have h0 : ∀ v, S.Db X v =
      num X (fun c => (S.Dou X c ∧ S.HasWT (S.nb c)) ∧ S.apex c = v) +
        num X (fun c => (S.Dou X c ∧ S.HasWT (S.ob c)) ∧ S.apex c = v) := by
    intro v
    unfold Db
    classical
    refine congrArg₂ (· + ·) (num_eq fun c _ => ?_) (num_eq fun c _ => ?_)
    · exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
    · exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
  have h3 : S.DD X = num X (fun c => S.Dou X c ∧ S.HasWT (S.nb c)) +
      num X (fun c => S.Dou X c ∧ S.HasWT (S.ob c)) := by
    unfold DD
    classical
    exact congrArg₂ (· + ·) (num_eq fun _ _ => Iff.rfl) (num_eq fun _ _ => Iff.rfl)
  rw [sum_congr rfl fun v _ => h0 v, sum_add_distrib, h3]
  have h1 : ∑ v ∈ S.nms X, num X (fun c => (S.Dou X c ∧ S.HasWT (S.nb c)) ∧ S.apex c = v) =
      num X (fun c => S.Dou X c ∧ S.HasWT (S.nb c)) :=
    sum_num (P := fun c => S.Dou X c ∧ S.HasWT (S.nb c)) (S.nms X) S.apex
      fun y hy _ => org_nms (hX.pv_mem hy)
  have h2 : ∑ v ∈ S.nms X, num X (fun c => (S.Dou X c ∧ S.HasWT (S.ob c)) ∧ S.apex c = v) =
      num X (fun c => S.Dou X c ∧ S.HasWT (S.ob c)) :=
    sum_num (P := fun c => S.Dou X c ∧ S.HasWT (S.ob c)) (S.nms X) S.apex
      fun y hy _ => org_nms (hX.pv_mem hy)
  rw [h1, h2]

/-- `X` has as many vertices as walls: the plain walls, the loaded walls, and the links that lead
out of
`X` -/
theorem sum_cop (h : S.Glued) (hX : S.TSet X) : ∑ v ∈ S.nms X, (S.res X).cop v =
    num X S.Post + num X (fun q => 0 < S.dm q) + (S.exits X).card := by
  have h0 : ∀ v, (S.res X).cop v = num X (fun y => (S.res X).Wall y ∧ S.org y = v) := by
    intro v
    unfold cop
    classical
    refine num_set fun y => ?_
    constructor
    · intro hy
      obtain ⟨h1, h2⟩ := mem_filter.1 hy
      have h3 : (S.res X).Wall y := mem_W.1 h1
      exact ⟨h3.1, h3, h2⟩
    · rintro ⟨_, h2, h3⟩
      exact mem_filter.2 ⟨mem_W.2 h2, h3⟩
  rw [sum_congr rfl fun v _ => h0 v]
  have h1 : ∑ v ∈ S.nms X, num X (fun y => (S.res X).Wall y ∧ S.org y = v) =
      num X (fun y => (S.res X).Wall y) :=
    sum_num (P := fun y => (S.res X).Wall y) (S.nms X) S.org fun y hy _ => org_nms hy
  have h2 : num X (fun y => (S.res X).Wall y) = num X (fun y => S.Wall y) +
      num X (fun y => S.Link y ∧ S.lk y ∉ X) := by
    refine num_split (fun y hy => ?_) fun y _ h1 h2 => h1.2 h2.1
    rw [wall_res hX.1, mem_exits]
    constructor
    · rintro (h1 | h1)
      · exact Or.inl h1.1
      · exact Or.inr h1.2
    · rintro (h1 | h1)
      · exact Or.inl ⟨h1, hy⟩
      · exact Or.inr ⟨hy, h1⟩
  have h3 : num X (fun y => S.Wall y) = num X S.Post + num X (fun q => 0 < S.dm q) := by
    refine num_split (fun y hy => ?_) fun y _ h1 h2 => ?_
    · constructor
      · intro h1
        rcases Nat.eq_zero_or_pos (S.dm y) with h2 | h2
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr h2
      · rintro (h1 | h1)
        · exact h1.1
        · exact ⟨hX.1 hy, h.dmW y (hX.1 hy) h1⟩
    · have h3 : S.dm y = 0 := h1.2
      omega
  have h4 : (S.exits X).card = num X (fun y => S.Link y ∧ S.lk y ∉ X) := by
    unfold exits
    exact num_eq fun _ _ => Iff.rfl
  rw [h1, h2, h3, h4]

/-- **The sum of all charges** (Lemma 7.2). For a fragment, two links lead out of `X`; for all of
`S`, none -/
theorem Min.net_sum (M : Min r S d k) (hX : S.TSet X) :
    ∑ v ∈ S.nms X, S.net X v =
      2 * ((S.exits X).card : ℤ) + S.phi X + S.lam X + S.DD X := by
  have h1 : ∑ v ∈ S.nms X, S.net X v = 2 * ((∑ v ∈ S.nms X, (S.res X).cop v : ℕ) : ℤ) -
      ((∑ v ∈ S.nms X, S.U X v : ℕ) : ℤ) - ((∑ v ∈ S.nms X, S.E X v : ℕ) : ℤ) +
        ((∑ v ∈ S.nms X, S.Db X v : ℕ) : ℤ) := by
    simp only [net, sum_add_distrib, sum_sub_distrib, mul_sum, Nat.cast_sum]
  have h2 := sum_cop M.glued hX
  have h3 := M.sum_U hX
  have h4 := M.sum_E hX
  have h5 := sum_Db hX
  have h6 := M.num_links hX
  have h7 := M.num_cases hX
  rw [h1, h2, h3, h4, h5]
  omega

/-- **A convex vertex** (equation (7.2)): if the angle of `X` at `v` is less than 180
degrees, no link inside `X` is reflex at `v`, so `net = 2 * copies - E`; and this is at least 1 -/
theorem Min.net_convex (M : Min r S d k) (hX : S.TSet X) (hv : v ∈ S.nms X)
    (hl : (S.res X).tot v < 1) :
    S.net X v = 2 * ((S.res X).cop v : ℤ) - S.E X v ∧ S.E X v ≤ 1 ∧ 1 ≤ S.net X v := by
  classical
  have h := M.glued
  have no : ∀ s, S.Mk s → s ∈ X → S.lk s ∈ X → S.org s = v → False := by
    intro s h1 h2 h3 h4
    have h5 := M.mk_tot hX h1 h2 h3
    rw [h4] at h5
    exact absurd hl (not_lt.2 h5)
  have u0 : S.U X v = 0 := by
    rw [M.U_eq hX v]
    refine sum_eq_zero fun s hs => ?_
    obtain ⟨a1, a2, a3, a4⟩ := mem_filter.1 hs
    exact (no s a3 a1 a2 a4).elim
  have d1 : ∀ c, S.Dou X c → c ∈ X → S.apex c = v → False := fun c hc hcX e =>
    no _ hc.2.1 (hX.pv_mem hcX) hc.2.2.2.1 e
  have d0 : S.Db X v = 0 := by
    unfold Db
    rw [Nat.add_eq_zero_iff, card_eq_zero, card_eq_zero]
    constructor
    · refine eq_empty_of_forall_notMem fun c hc => ?_
      obtain ⟨a1, a2, a3, _⟩ := mem_filter.1 hc
      exact d1 c a2 a1 a3
    · refine eq_empty_of_forall_notMem fun c hc => ?_
      obtain ⟨a1, a2, a3, _⟩ := mem_filter.1 hc
      exact d1 c a2 a1 a3
  have hE := M.E_le hX v
  have hc := M.cop_pos hX hv
  have hn : S.net X v = 2 * ((S.res X).cop v : ℤ) - S.E X v := by
    unfold net
    omega
  refine ⟨hn, hE, ?_⟩
  omega

end Reg
end VertexGuards

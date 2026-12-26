/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.Lobes

/-! # The weights of the components modulo 3

The end of the proof of Corollary 5.4, equation (5.2), for every cut in the
sense of `Cut`. `Windows.inner`: a component that contains one inner interval has a weight that is 1
modulo 3 (`val6` is 0 modulo 18). `Windows.outer`: the component that contains the first and the
last interval has a weight that is 2 modulo 3 (`val6` is 6 modulo 18). -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg
open Finset

variable {D V : Type} [DecidableEq D] {S : Reg D V} {r : Rule V} {d : D} {k : ℕ} {x y : D}
  {z : V} {m : ℕ} {ρ : ℕ → D} {I : Finset ℕ} {t : Finset D} {i j l : ℕ}

/-- the triangles at `n` consecutive places of the fan, from the place `a` on -/
abbrev part (S : Reg D V) (ρ : ℕ → D) (a n : ℕ) : Finset D := S.band n fun l => ρ (a + l)

theorem mem_part {a n : ℕ} : x ∈ S.part ρ a n ↔ ∃ l, a ≤ l ∧ l < a + n ∧ x ∈ S.tri (ρ l) := by
  rw [part, mem_band]
  constructor
  · rintro ⟨l, h1, h2⟩
    exact ⟨a + l, by omega, by omega, h2⟩
  · rintro ⟨l, h1, h2, h3⟩
    exact ⟨l - a, by omega, by rwa [show a + (l - a) = l by omega]⟩

theorem Row.pv_not_wsh (M : Min r S d k) (R : S.Row z m ρ) (hl : l < m) :
    S.pv (ρ l) ∉ S.wsh m ρ := by
  intro hc
  obtain ⟨i, hi, e, _⟩ := mem_wsh.1 hc
  refine R.pv_ne M hi ?_
  have h1 : S.dst (S.pv (ρ l)) = S.org (S.pv (ρ i)) := by rw [e]; rfl
  rw [← h1, M.glued.dst_pv (R.memA hl), R.org_eq hl]

theorem Row.rho_not_wsh (M : Min r S d k) (R : S.Row z m ρ) (hl : l < m) :
    ρ l ∉ S.wsh m ρ := by
  intro hc
  obtain ⟨i, hi, e, _⟩ := mem_wsh.1 hc
  exact R.nx_ne M hi (e ▸ R.org_eq hl)

/-- **One interval is taken out of a set `B` of triangles**: the weight goes down by 1, and by 2 for
each loaded wall opposite `z`. -/
theorem Cut.out_window (M : Min r S d k) (C : S.Cut z m ρ I t)
    (wish : ∀ x ∈ S.band m ρ, S.dm x = if x ∈ S.wsh m ρ then 1 else 0)
    (ha : ∀ x ∈ S.A, S.am x = 0) {B : Finset D} (hB : S.TSet B) {a n : ℕ} (hn : 0 < n)
    (hm : a + n ≤ m) (hin : ∀ l < n, ρ (a + l) ∈ B) (hout : ∀ l < n, a + l ∉ I)
    (hf : S.Link (ρ a) → S.lk (ρ a) ∉ B)
    (hl : S.Link (S.pv (ρ (a + (n - 1)))) → S.lk (S.pv (ρ (a + (n - 1)))) ∉ B)
    (hopp : ∀ l < n, S.Link (S.nx (ρ (a + l))) → S.lk (S.nx (ρ (a + l))) ∈ B) :
    (S.res (B \ S.part ρ a n)).val6 + 6 + 12 * (S.wsh m ρ ∩ S.part ρ a n).card =
      (S.res B).val6 := by
  have h := M.glued
  have R := C.row.run M
  have hsub : S.part ρ a n ⊆ S.band m ρ := fun x hx => by
    obtain ⟨l, h1, h2, h3⟩ := mem_part.1 hx
    exact mem_band.2 ⟨l, by omega, h3⟩
  have R' : (S.res B).Strip n fun l => ρ (a + l) := by
    refine ⟨hin, fun i hi j hj h1 => ?_, hn, ⟨hin 0 hn, fun h1 => ?_⟩,
      ⟨hB.pv_mem (hin (n - 1) (by omega)), fun h1 => ?_⟩, fun i hi => ⟨?_, ?_⟩⟩
    · have := R.dis (a + i) (by omega) (a + j) (by omega) h1
      omega
    · obtain ⟨_, h2, h3⟩ := (link_res hB.1).1 h1
      exact hf h2 h3
    · obtain ⟨_, h2, h3⟩ := (link_res hB.1).1 h1
      exact hl h2 h3
    · refine (link_res hB.1).2 ⟨hB.pv_mem (hin i (by omega)), (R.step (a + i) (by omega)).1, ?_⟩
      rw [res_pv, R.lk_pv (show a + i + 1 < m by omega)]
      exact hin (i + 1) hi
    · exact (R.step (a + i) (by omega)).2
  have h1 := R'.value (h.res hB) fun i hi h1 h2 => by
    obtain ⟨_, h3, _⟩ := (link_res hB.1).1 h1
    exact C.row.opp_band M (by omega) h3 (hsub h2)
  change (S.res (B \ S.part ρ a n)).val6 +
    6 * (((range n).filter fun i => ¬ (S.res B).Link (S.nx (ρ (a + i)))).card + 1) +
    6 * (∑ x ∈ S.part ρ a n, S.dm x) + 12 * (∑ x ∈ S.part ρ a n, S.am x) = (S.res B).val6 at h1
  have e1 : ∑ x ∈ S.part ρ a n, S.am x = 0 :=
    sum_eq_zero fun x hx => ha x ((R.tset h).1 (hsub hx))
  have e2 : ∑ x ∈ S.part ρ a n, S.dm x = (S.wsh m ρ ∩ S.part ρ a n).card := by
    rw [sum_congr rfl fun x hx => wish x (hsub hx), ← card_filter]
    congr 1
    ext x
    rw [mem_filter, mem_inter, and_comm]
  have e3 : ((range n).filter fun i => ¬ (S.res B).Link (S.nx (ρ (a + i)))).card =
      (S.wsh m ρ ∩ S.part ρ a n).card := by
    have e4 : S.wsh m ρ ∩ S.part ρ a n =
        ((range n).filter fun i => ¬ (S.res B).Link (S.nx (ρ (a + i)))).image
          fun i => S.nx (ρ (a + i)) := by
      ext x
      rw [mem_inter, mem_image, mem_part]
      constructor
      · rintro ⟨h2, l, h3, h4, h5⟩
        obtain ⟨i, hi, h6, h7, _⟩ := mem_wsh.1 h2
        have h8 : i = l := R.uniq h hi (by omega) (h6 ▸ nx_mem_tri) h5
        subst h8
        refine ⟨i - a, mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩, ?_⟩
        · rw [show a + (i - a) = i by omega, ← h6]
          exact fun h9 => h7.2 ((link_res hB.1).1 h9).2.1
        · show S.nx (ρ (a + (i - a))) = x
          rw [show a + (i - a) = i by omega, ← h6]
      · rintro ⟨i, h2, rfl⟩
        obtain ⟨h3, h4⟩ := mem_filter.1 h2
        rw [mem_range] at h3
        refine ⟨?_, a + i, by omega, by omega, nx_mem_tri⟩
        rcases C.out (a + i) (by omega) (hout i h3) with h5 | h5
        · exact h5
        · exact (h4 ((link_res hB.1).2 ⟨hB.2 _ (hin i h3), h5.1, hopp i h3 h5.1⟩)).elim
    rw [e4, card_image_of_injOn]
    intro i hi j hj e
    have hi := mem_range.1 (mem_filter.1 (mem_coe.1 hi)).1
    have hj := mem_range.1 (mem_filter.1 (mem_coe.1 hj)).1
    have e : S.nx (ρ (a + i)) = S.nx (ρ (a + j)) := e
    have := R.uniq h (show a + i < m by omega) (show a + j < m by omega) nx_mem_tri
      (e ▸ nx_mem_tri)
    omega
  omega

/-- `val6` of a group, with any names for its two parts -/
theorem clv_eq {Y Q Y' Q' : Finset D} {g : Quot (S.Nb (Y ∪ Q))}
    (hY : ∀ x, x ∈ Y' ↔ x ∈ Y ∧ S.cls (Y ∪ Q) (S.org x) = g)
    (hQ : ∀ x, x ∈ Q' ↔ x ∈ Q ∧ S.cls (Y ∪ Q) (S.org x) = g) :
    S.clv Y Q g = (S.res Y').val6 + 12 * Q'.card := by
  classical
  have e1 : (Y.filter fun x => S.cls (Y ∪ Q) (S.org x) = g) = Y' := by
    ext x
    rw [mem_filter, hY]
  have e2 : (Q.filter fun x => S.cls (Y ∪ Q) (S.org x) = g) = Q' := by
    ext x
    rw [mem_filter, hQ]
  unfold clv
  rw [← e1, ← e2]

namespace Windows
variable (M : Min r S d k) (C : S.Cut z m ρ I t) (W : S.Windows m ρ I t)
include M C W

/-- a loaded wall opposite `z` belongs to the group behind an interval exactly if it stands in this
interval -/
theorem wsh_iff (hn : Nxt I i j) (hx : x ∈ S.wsh m ρ) :
    S.cls (S.rest m ρ t ∪ S.wsh m ρ) (S.org x) = S.F m ρ t (i + 1) ↔
      ∃ l < m, l ∉ I ∧ InW i j l ∧ x = S.nx (ρ l) := by
  obtain ⟨l, hl, e, _⟩ := mem_wsh.1 hx
  have hlI : l ∉ I := fun hc => (C.inn l hc).1 (e ▸ hx)
  have h1 : S.cls (S.rest m ρ t ∪ S.wsh m ρ) (S.org x) = S.F m ρ t l := by rw [F, e]
  have h2 : S.F m ρ t l = S.F m ρ t (i + 1) ↔ InW i j l := by
    rw [← W.place i j l hn hl hlI, W.win i hn.1]
    exact ⟨fun e => e ▸ C.F_win M hl hlI, C.F_eq M hl⟩
  rw [h1, h2]
  constructor
  · exact fun h3 => ⟨l, hl, hlI, h3, e⟩
  · rintro ⟨l', hl', _, h3, e'⟩
    rwa [(C.row.run M).uniq M.glued hl hl' (e ▸ nx_mem_tri) (e' ▸ nx_mem_tri)]

/-- A component consists of the triangles outside the fan that belong to its group, and of the
triangles of the fan between the two posts. -/
theorem mem_lobe (hn : Nxt I i j) : x ∈ S.lobe ρ I t (ρ (i + 1)) ↔
    (x ∈ S.rest m ρ t ∧
      S.cls (S.rest m ρ t ∪ S.wsh m ρ) (S.org x) = S.F m ρ t (i + 1)) ∨
    ∃ l < m, l ∉ I ∧ InW i j l ∧ x ∈ S.tri (ρ l) := by
  rw [W.win i hn.1, C.mem_win M]
  refine or_congr Iff.rfl (exists_congr fun l => and_congr_right fun hl => and_congr_right fun hlI
    =>
    and_congr_left fun _ => ?_)
  rw [← W.place i j l hn hl hlI, W.win i hn.1]
  exact ⟨fun e => e ▸ C.F_win M hl hlI, C.F_eq M hl⟩

theorem lk_mem (hn : Nxt I i j) (hl : l < m) (hlI : l ∉ I) (hw : InW i j l)
    (h1 : S.Link (S.nx (ρ l))) : S.lk (S.nx (ρ l)) ∈ S.lobe ρ I t (ρ (i + 1)) :=
  C.lobe_link M ((C.tset_lobe M).2 _ ((W.place i j l hn hl hlI).2 hw)) h1
    (C.rest_wind (C.lk_rest M hl h1 hlI))

omit C M W in
/-- a triangle at a place in `I` lies in no component -/
theorem post_not (hi : i ∈ I) (hx : x ∈ S.tri (ρ i)) : x ∉ S.lobe ρ I t y := fun h1 =>
  (mem_wind.1 (Cut.lobe_sub h1)).2.1 i hi hx

theorem lk_first (hi : i ∈ I) : S.lk (ρ (i + 1)) ∉ S.lobe ρ I t y := by
  rw [(C.row.run M).lk_succ M.glued (W.nb i hi).2.1]
  exact Windows.post_not hi pv_mem_tri

theorem lk_last (hj : j ∈ I) : S.lk (S.pv (ρ (j - 1))) ∉ S.lobe ρ I t y := by
  have h1 := W.nb j hj
  have h2 := C.sub j hj
  rw [(C.row.run M).lk_pv (by omega), show j - 1 + 1 = j by omega]
  exact Windows.post_not hj mem_tri_self

omit C M W [DecidableEq D] in
theorem no_post (hn : Nxt I i j) (hw : InW i j l) (_h1 : l ≠ i) (_h2 : l ≠ j) : l ∉ I := by
  classical
  intro hc
  rcases hn.2.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have := h4 l hc
    rcases hw with hw | hw <;> omega
  · have := h3 l hc
    have := h4 l hc
    rcases hw with hw | hw <;> omega

theorem inner (ha : ∀ x ∈ S.A, S.am x = 0) (hn : Nxt I i j) (hij : i < j) :
    (S.res (S.lobe ρ I t (ρ (i + 1)))).val6 % 18 = 0 := by
  have hi := W.nb i hn.1
  have hj := W.nb j hn.2.1
  have hjm := C.sub j hn.2.1
  have hne : i + 1 ≠ j := fun e => hi.2.2.1 (e ▸ hn.2.1)
  have hW : ∀ l, InW i j l ↔ i < l ∧ l < j := fun l => by unfold InW; omega
  have hI : ∀ l, i < l → l < j → l ∉ I := fun l h1 h2 =>
    no_post hn ((hW l).2 ⟨h1, h2⟩) (by omega) (by omega)
  have h1 := C.out_window M W.wish ha (C.tset_lobe M (x := ρ (i + 1))) (a := i + 1)
    (n := j - (i + 1)) (by omega) (by omega)
    (fun l hl => (W.place i j _ hn (by omega) (hI _ (by omega) (by omega))).2
      ((hW _).2 ⟨by omega, by omega⟩)) (fun l hl => hI _ (by omega) (by omega))
    (fun _ => W.lk_first M C hn.1)
    (fun _ => by
      rw [show i + 1 + (j - (i + 1) - 1) = j - 1 by omega]
      exact W.lk_last M C hn.2.1)
    (fun l hl h1 => W.lk_mem M C hn (by omega) (hI _ (by omega) (by omega))
      ((hW _).2 ⟨by omega, by omega⟩) h1)
  have h2 := W.group i hn.1
  rw [clv_eq (Y' := S.lobe ρ I t (ρ (i + 1)) \ S.part ρ (i + 1) (j - (i + 1)))
    (Q' := S.wsh m ρ ∩ S.part ρ (i + 1) (j - (i + 1)))] at h2
  · omega
  · intro x
    rw [mem_sdiff, W.mem_lobe M C hn, mem_part]
    constructor
    · rintro ⟨h3 | ⟨l, _, _, h4, h5⟩, h6⟩
      · exact h3
      · rw [hW] at h4
        exact (h6 ⟨l, by omega, by omega, h5⟩).elim
    · refine fun h3 => ⟨Or.inl h3, ?_⟩
      rintro ⟨l, _, h4, h5⟩
      exact (mem_rest.1 h3.1).2.1 (mem_band.2 ⟨l, by omega, h5⟩)
  · intro x
    rw [mem_inter, mem_part]
    refine and_congr_right fun hx => ?_
    rw [W.wsh_iff M C hn hx]
    constructor
    · rintro ⟨l, h3, h4, h5⟩
      obtain ⟨p, hp, e, _⟩ := mem_wsh.1 hx
      have h6 : p = l := (C.row.run M).uniq M.glued hp (by omega) (e ▸ nx_mem_tri) h5
      subst h6
      exact ⟨p, hp, hI _ (by omega) (by omega), (hW _).2 ⟨by omega, by omega⟩, e⟩
    · rintro ⟨l, _, _, h4, e⟩
      rw [hW] at h4
      exact ⟨l, by omega, by omega, e ▸ nx_mem_tri⟩

theorem outer (ha : ∀ x ∈ S.A, S.am x = 0) (hn : Nxt I i j) (hji : j ≤ i) :
    (S.res (S.lobe ρ I t (ρ (i + 1)))).val6 % 18 = 6 := by
  have hi := W.nb i hn.1
  have hj := W.nb j hn.2.1
  have hjm := C.sub j hn.2.1
  have R := C.row.run M
  have hW : ∀ l, InW i j l ↔ l < j ∨ i < l := fun l => by unfold InW; omega
  have hI : ∀ l, l < j ∨ i < l → l ∉ I := fun l h1 =>
    no_post hn ((hW l).2 h1) (by omega) (by omega)
  set L := S.lobe ρ I t (ρ (i + 1)) with hL
  have hT : S.TSet L := C.tset_lobe M
  have h1 := C.out_window M W.wish ha hT (a := i + 1)
    (n := m - (i + 1)) (by omega) (by omega)
    (fun l hl => (W.place i j _ hn (by omega) (hI _ (by omega))).2
      ((hW _).2 (by omega))) (fun l hl => hI _ (by omega))
    (fun _ => W.lk_first M C hn.1)
    (fun h2 => by
      have := (R.link_pv (show i + 1 + (m - (i + 1) - 1) < m by omega)).1 h2
      omega)
    (fun l hl h1 => W.lk_mem M C hn (by omega) (hI _ (by omega)) ((hW _).2 (by omega)) h1)
  have hT2 : S.TSet (S.part ρ (i + 1) (m - (i + 1))) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> obtain ⟨l, h2, h3, h4⟩ := mem_part.1 hx
    · exact M.glued.tri_sub (C.row.memA (by omega)) h4
    · exact mem_part.2 ⟨l, h2, h3, (M.glued.tset_tri (C.row.memA (by omega))).2 x h4⟩
  have h2 := C.out_window M W.wish ha (TSet.sdiff M.glued hT hT2) (a := 0)
    (n := j) (by omega) (by omega)
    (fun l hl => mem_sdiff.2 ⟨(W.place i j _ hn (by omega) (hI _ (by omega))).2
      ((hW _).2 (by omega)), fun hc => by
        obtain ⟨p, h3, h4, h5⟩ := mem_part.1 hc
        have := R.uniq M.glued (by omega) (by omega) mem_tri_self h5
        omega⟩)
    (fun l hl => hI _ (by omega))
    (fun h2 => by
      have := (R.link_iff M.glued (show 0 < m by omega)).1 h2
      omega)
    (fun _ hc => by
      rw [show 0 + (j - 1) = j - 1 by omega] at hc
      exact W.lk_last M C hn.2.1 (mem_sdiff.1 hc).1)
    (fun l hl h1 => mem_sdiff.2 ⟨W.lk_mem M C hn (by omega) (hI _ (by omega))
      ((hW _).2 (by omega)) h1, fun hc => by
        obtain ⟨p, h3, h4, h5⟩ := mem_part.1 hc
        exact C.row.opp_band M (show 0 + l < m by omega) h1 (mem_band.2 ⟨p, by omega, h5⟩)⟩)
  have h3 := W.group i hn.1
  have hdis : Disjoint (S.wsh m ρ ∩ S.part ρ (i + 1) (m - (i + 1)))
      (S.wsh m ρ ∩ S.part ρ 0 j) := by
    refine disjoint_left.2 fun x h4 h5 => ?_
    obtain ⟨p, h6, h7, h8⟩ := mem_part.1 (mem_inter.1 h4).2
    obtain ⟨q, h9, h10, h11⟩ := mem_part.1 (mem_inter.1 h5).2
    have := R.uniq M.glued (by omega) (by omega) h8 h11
    omega
  rw [clv_eq (Y' := (L \ S.part ρ (i + 1) (m - (i + 1))) \ S.part ρ 0 j)
    (Q' := (S.wsh m ρ ∩ S.part ρ (i + 1) (m - (i + 1))) ∪ (S.wsh m ρ ∩ S.part ρ 0 j)),
    card_union_of_disjoint hdis] at h3
  · omega
  · intro x
    rw [mem_sdiff, mem_sdiff, hL, W.mem_lobe M C hn, mem_part, mem_part]
    constructor
    · rintro ⟨⟨h3 | ⟨l, _, _, h4, h5⟩, h6⟩, h7⟩
      · exact h3
      · rw [hW] at h4
        rcases h4 with h4 | h4
        · exact (h7 ⟨l, by omega, by omega, h5⟩).elim
        · exact (h6 ⟨l, by omega, by omega, h5⟩).elim
    · refine fun h3 => ⟨⟨Or.inl h3, ?_⟩, ?_⟩ <;>
      · rintro ⟨l, _, h4, h5⟩
        exact (mem_rest.1 h3.1).2.1 (mem_band.2 ⟨l, by omega, h5⟩)
  · intro x
    rw [← inter_union_distrib_left, mem_inter, mem_union, mem_part, mem_part]
    refine and_congr_right fun hx => ?_
    rw [W.wsh_iff M C hn hx]
    obtain ⟨p, hp, e, _⟩ := mem_wsh.1 hx
    constructor
    · rintro (⟨l, h3, h4, h5⟩ | ⟨l, h3, h4, h5⟩) <;>
      · have h6 : p = l := R.uniq M.glued hp (by omega) (e ▸ nx_mem_tri) h5
        subst h6
        exact ⟨p, hp, hI _ (by omega), (hW _).2 (by omega), e⟩
    · rintro ⟨l, _, _, h4, e'⟩
      rw [hW] at h4
      rcases h4 with h4 | h4
      · exact Or.inr ⟨l, by omega, by omega, e' ▸ nx_mem_tri⟩
      · exact Or.inl ⟨l, by omega, by omega, e' ▸ nx_mem_tri⟩

end Windows
end Reg
end VertexGuards

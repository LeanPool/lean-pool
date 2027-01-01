/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.SideCap

/-! # Hubs at regular vertices of a smallest fragment

Lemma 6.4: if a regular vertex of `X` is a hub, the inner components at this hub lie
in `X` and are trivial fragments. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S T : Reg D V} {r : Rule V} {d c : D} {k : ℕ} {x y q : D}
  {z u : V} {m : ℕ} {ρ : ℕ → D} {I : Finset ℕ} {t K X : Finset D} {i j l : ℕ} {G : Finset V}
  {κ : Gate D}

/-- **A connected set that contains none of the triangles taken out lies in one component.** -/
theorem Windows.in_one (M : Min r S d k) (C : S.Cut z m ρ I t) (W : S.Windows m ρ I t)
    (hK : S.TSet K) (hc : (S.res K).Conn) (hw : K ⊆ S.wind ρ I t) (hd : q ∈ K) :
    ∃ i ∈ I, K ⊆ S.lobe ρ I t (ρ (i + 1)) := by
  obtain ⟨i, hi, h1⟩ := W.all q (hw hd)
  refine ⟨i, hi, ?_⟩
  have h2 : (S.res K).Closed (S.lobe ρ I t (ρ (i + 1)) ∩ K) :=
    Closed.trace hw hK (C.closed_lobe M)
  have h3 := hc.2 _ h2 ⟨q, mem_inter.2 ⟨h1, hd⟩⟩
  intro w hw'
  have h4 : w ∈ S.lobe ρ I t (ρ (i + 1)) ∩ K := by
    rw [h3]
    exact hw'
  exact (mem_inter.1 h4).1

/-- if the rest of a fragment contains none of the triangles taken out, all components but one lie
in the fragment -/
theorem Side.all_but_one (M : Min r S d k) (H : S.Side d X x y κ) (C : S.Cut z m ρ I t)
    (W : S.Windows m ρ I t) (hw : ∀ q ∈ S.A, q ∉ X → q ∈ S.wind ρ I t) :
    ∃ i ∈ I, ∀ j ∈ I, j ≠ i → S.lobe ρ I t (ρ (j + 1)) ⊆ X := by
  obtain ⟨i, hi, h1⟩ := W.in_one M C (TSet.compl M.glued H.ts) (H.connR M)
    (fun q hq => hw q (mem_sdiff.1 hq).1 (mem_sdiff.1 hq).2) (mem_sdiff.2 ⟨M.hd, H.nd⟩)
  refine ⟨i, hi, fun j hj hji q hq => ?_⟩
  by_contra hc
  exact hji (W.eq_of_mem M C hj hi hq (h1 (mem_sdiff.2 ⟨(C.tset_lobe M).1 hq, hc⟩)))

/-- the loaded wall of a trivial fragment `M_j` is not exceptional -/
theorem Side.capWish {d' : D} (M : Min r S d k) (H : S.Side d' X x y .wall) (hc : X.card = 3) :
    S.CapWish (S.nx x) := by
  obtain ⟨_, h2, _, h4, _⟩ := H.cap M hc
  have h := M.glued
  have hxA := H.x_mem.2.1.1
  have hy : S.WT (S.nx (S.lk y)) := H.gy
  refine ⟨by omega, ?_, ?_⟩
  · rw [h2] at hy
    exact hy
  · rw [h.pv_nx hxA]
    exact H.gx

section
variable (M : Min r S d k) (H : MinSide r S d X x y κ)
include M H

omit M in
/-- a fragment that is contained in `X` and not equal to `X` is trivial -/
theorem MinSide.small {X' : Finset D} {x' y' : D} {κ' : Gate D} (h1 : S.Side d X' x' y' κ')
    (h2 : X' ⊆ X) (h3 : q ∈ X) (h4 : q ∉ X') : X'.card = 3 :=
  H.least S X' x' y' κ' (Or.inl .refl) h1 (card_lt_card ⟨h2, fun h => h4 (h h3)⟩)

/-- **Lemma 6.4.** Let the regular vertex `u` be a hub. The components with one inner
interval lie in `X` and are trivial fragments. -/
theorem MinSide.reg_chain (hu : S.Regular X x y κ u) (R : S.Row u m ρ) (hv : 2 ≤ S.v0 u)
    (hn : Nxt (S.pst m ρ) i j) (hij : i < j) :
    S.lobe ρ (S.pst m ρ) ∅ (ρ (i + 1)) ⊆ X ∧ (S.lobe ρ (S.pst m ρ) ∅ (ρ (i + 1))).card = 3 ∧
      S.Side d (S.lobe ρ (S.pst m ρ) ∅ (ρ (i + 1))) (ρ (i + 1)) (S.pv (ρ (j - 1))) .wall := by
  have h := M.glued
  have C := R.cut M
  have W := M.chain R (by omega)
  have hpX : ∀ i ∈ S.pst m ρ, ρ i ∈ X := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_pst.1 hi
    have h3 := H.side.posts_in M hu h2 (by rw [h.pv_nx (R.memA h1), R.org_eq h1])
    have := H.side.ts.pv_mem h3
    rwa [h.pv_nx (R.memA h1)] at this
  obtain ⟨o, ho, h1⟩ := H.side.all_but_one M C W fun q hq hqX => mem_wind.2 ⟨hq, fun i hi h2 => by
    have h3 := H.side.ts.tri_sub (hpX i hi)
    exact hqX (h3 h2), notMem_empty q⟩
  -- all components but one are trivial, so inner
  have key : ∀ i j, Nxt (S.pst m ρ) i j → i ≠ o →
      (S.lobe ρ (S.pst m ρ) ∅ (ρ (i + 1))).card = 3 ∧ S.Side d (S.lobe ρ (S.pst m ρ) ∅ (ρ (i + 1)))
        (ρ (i + 1)) (S.pv (ρ (j - 1))) .wall ∧ i < j := by
    intro i j hn hio
    have h2 := h1 i hn.1 hio
    have h3 := Side.of_chain M R hv hn fun h4 => H.side.nd (h2 h4)
    have h4 := MinSide.small H h3 h2 (hpX i hn.1) (Windows.post_not hn.1 Reg.mem_tri_self)
    refine ⟨h4, h3, ?_⟩
    have h5 := (h3.cap M h4).2.2.2.2.1
    rw [W.org_first C hn.1] at h5
    exact (W.inn_iff M C hn).1 h5
  have hio : i ≠ o := by
    rintro rfl
    obtain ⟨a, ha, h2⟩ := exists_last_post ⟨i, hn.1⟩
    obtain ⟨b, hb⟩ := exists_nxt ha
    have h3 : b ≤ a := h2 b hb.2.1
    have h4 : a ≠ i := fun e => by
      subst e
      have := hn.unique hb
      omega
    have := (key a b hb h4).2.2
    omega
  exact ⟨h1 i hn.1 hio, (key i j hn hio).1, (key i j hn hio).2.1⟩

open Classical in
/-- **At a regular vertex `u` there is one trivial fragment less than there are plain triangles with
apex `u`** (none if there is no such triangle). -/
theorem MinSide.cap_count (hu : S.Regular X x y κ u) :
    ((X.filter fun q => S.CapWish q).filter fun q => S.org (S.pv q) = u).card = S.v0 u - 1 := by
  have h := M.glued
  obtain ⟨q0, hq0, hq0u⟩ := hu.1
  obtain ⟨m, ρ, R⟩ := M.exists_row (H.side.ts.1 hq0)
  rw [hq0u] at R
  -- a trivial fragment lies between two plain triangles
  have back : ∀ q ∈ X, S.CapWish q → S.org (S.pv q) = u →
      ∃ l, l + 2 < m ∧ l ∈ S.pst m ρ ∧ l + 2 ∈ S.pst m ρ ∧ S.nx (ρ (l + 1)) = q := by
    intro q hq hc he
    have hqA := H.side.ts.1 hq
    obtain ⟨h1, h2, h3⟩ := hc
    have hw : S.Wall q := ⟨hqA, h.dmW q hqA h1⟩
    obtain ⟨l1, l2⟩ := M.links_of_wall hw
    obtain ⟨l, hl, e⟩ := R.index (h.pvA hqA) he
    have e2 : S.nx (ρ l) = q := by rw [e, h.nx_pv hqA]
    have e3 : S.pv (ρ l) = S.nx q := by rw [e, h.pv_pv hqA]
    have n1 : l ≠ 0 := fun e0 => by
      subst e0
      exact R.first.2 (e ▸ l2)
    have n2 : l + 1 < m := by
      by_contra hc
      obtain rfl : l = m - 1 := by omega
      exact R.last.2 (e3 ▸ l1)
    obtain ⟨l, rfl⟩ : ∃ a, l = a + 1 := ⟨l - 1, by omega⟩
    refine ⟨l, n2, mem_pst.2 ⟨by omega, ?_⟩, mem_pst.2 ⟨n2, ?_⟩, e2⟩
    · rw [← e, R.lk_succ h hl, h.pv_pv (R.memA (by omega))] at h3
      exact h3.1
    · rw [← e3, ← R.succ n2] at h2
      exact h2.1
  rcases Nat.lt_or_ge (S.v0 u) 2 with hv | hv
  · -- at most one plain triangle: no trivial fragments
    rw [show S.v0 u - 1 = 0 by omega, card_eq_zero, filter_eq_empty_iff]
    intro q hq he
    obtain ⟨h1, h2⟩ := mem_filter.1 hq
    obtain ⟨l, h3, h4, h5, _⟩ := back q h1 h2 he
    rw [R.v0_eq] at hv
    have := card_le_one.1 (show (S.pst m ρ).card ≤ 1 by omega) _ h4 _ h5
    omega
  · have hne : (S.pst m ρ).Nonempty := card_pos.1 (by rw [← R.v0_eq]; omega)
    obtain ⟨a, ha, hlast⟩ := exists_last_post hne
    have e : ((X.filter fun q => S.CapWish q).filter fun q => S.org (S.pv q) = u) =
        ((S.pst m ρ).erase a).image fun i => S.nx (ρ (i + 1)) := by
      ext q
      simp only [mem_filter, mem_image, mem_erase]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        obtain ⟨l, _, h5, h6, h7⟩ := back q h1 h2 h3
        have := hlast _ h6
        exact ⟨l, ⟨by omega, h5⟩, h7⟩
      · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
        obtain ⟨j, hn⟩ := exists_nxt h2
        have hij : i < j := by
          rcases hn.2.2 with h3 | h3
          · exact h3.1
          · have := h3.1 a ha
            have := hlast i h2
            omega
        obtain ⟨h3, h4, h5⟩ := MinSide.reg_chain M H hu R hv hn hij
        have h6 := h3 (h5.ts.2 _ h5.x_mem.1)
        refine ⟨⟨h6, h5.capWish M h4⟩, ?_⟩
        have h7 := H.side.ts.1 (h3 h5.x_mem.1)
        have h8 := ((M.chain R (by omega)).nb i h2).2.1
        rw [h.pv_nx h7, R.org_eq h8]
    rw [e, card_image_of_injOn, card_erase_of_mem ha, ← R.v0_eq]
    intro i hi j hj e
    have hW := M.chain R (by omega)
    have hi := (hW.nb i (mem_erase.1 (mem_coe.1 hi)).2).2.1
    have hj := (hW.nb j (mem_erase.1 (mem_coe.1 hj)).2).2.1
    have := R.index_inj hi hj (h.nx_inj (R.memA hi) (R.memA hj) e)
    omega

end
end Reg
end VertexGuards

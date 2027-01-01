/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.SideDefs

/-! # The components at a hub are fragments; the set `A` is a fragment

Lemma 6.1 for the sets `M_j` and `Q` of a hub (`Side.of_chain`) and for the set `A`
of a reflex pair (`Side.of_flag_out`), with the weights of Corollaries 5.4 and
5.7. The set `Z` follows in `SideIn`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S T : Reg D V} {r : Rule V} {d c : D} {k : ℕ} {x y q : D}
  {z u : V} {m : ℕ} {ρ : ℕ → D} {I : Finset ℕ} {t K : Finset D} {i j l : ℕ} {G : Finset V}

/-- a wall without demand is the wall of a plain triangle -/
theorem Min.wt (M : Min r S d k) (h : S.Post c) : S.WT c := ⟨h, M.links_of_wall h.1⟩

namespace Windows
variable (M : Min r S d k) (C : S.Cut z m ρ I t) (W : S.Windows m ρ I t)
include M C W

/-- a component is inner exactly if it does not contain the first and the last interval -/
theorem inn_iff (hn : Nxt I i j) : S.Inn (S.lobe ρ I t (ρ (i + 1))) z ↔ i < j := by
  have h := M.glued
  have R := C.row
  have hm := R.pos
  have hi := W.nb i hn.1
  have hj := W.nb j hn.2.1
  constructor
  · intro h1
    by_contra hc
    have h0 : 0 ∉ I := by
      intro h0
      exact Nat.lt_irrefl 0 (W.nb 0 h0).1
    have h2 := (W.place i j 0 hn hm h0).2 (Or.inr ⟨by omega, Or.inl hj.1⟩)
    exact (h1 _ h2 ((R.wall_iff h hm).2 rfl)).1 (R.org_eq hm)
  · intro hij q hq hw
    have hqA := (C.tset_lobe M).1 hq
    have key : ∀ l < m, q ∈ S.tri (ρ l) → i < l ∧ l < j := by
      intro l hl h1
      rcases (W.mem_lobe M C hn).1 hq with h2 | ⟨l', hl', _, h2, h3⟩
      · exact ((mem_rest.1 h2.1).2.1 (Reg.mem_band.2 ⟨l, hl, h1⟩)).elim
      · rw [(R.run M).uniq h hl hl' h1 h3]
        rcases h2 with h2 | h2 <;> omega
    constructor
    · intro e
      obtain ⟨l, hl, rfl⟩ := R.index hqA e
      have := key l hl Reg.mem_tri_self
      rw [(R.wall_iff h hl)] at hw
      omega
    · intro e
      obtain ⟨l, hl, e1⟩ := R.index (h.nxA q hqA) e
      have e2 : S.pv (ρ l) = q := by rw [e1, h.pv_nx hqA]
      have := key l hl (e2 ▸ Reg.pv_mem_tri)
      rw [← e2, R.wall_pv_iff hl] at hw
      have := C.sub j hn.2.1
      omega

omit W in
/-- no triangle of a component is plain with apex `z`, if all these triangles are taken out -/
theorem quiet (hI : S.pst m ρ ⊆ I) (hq : q ∈ S.lobe ρ I t x) (hp : S.Post q) :
    S.org (S.pv q) ≠ z := by
  have h := M.glued
  intro e
  have hqA := (C.tset_lobe M).1 hq
  obtain ⟨l, hl, e1⟩ := C.row.index (h.pvA hqA) e
  have e2 : S.nx (ρ l) = q := by rw [e1, h.nx_pv hqA]
  exact Windows.post_not (hI (mem_pst.2 ⟨hl, e2 ▸ hp⟩)) (e2 ▸ Reg.nx_mem_tri) hq

omit M in
theorem org_first (hi : i ∈ I) : S.org (ρ (i + 1)) = z := C.row.org_eq (W.nb i hi).2.1

omit W in
theorem dst_last (hj : j ∈ I) : S.dst (S.pv (ρ (j - 1))) = z := by
  have := C.sub j hj
  rw [M.glued.dst_pv (C.row.memA (by omega)), C.row.org_eq (by omega)]

theorem gate_first (hi : i ∈ S.pst m ρ) (hI : i ∈ I) : S.WT (S.pv (S.lk (ρ (i + 1)))) := by
  have h := M.glued
  rw [(C.row.run M).lk_succ h (W.nb i hI).2.1, h.pv_pv (C.row.memA (C.sub i hI))]
  exact M.wt (mem_pst.1 hi).2

theorem gate_last (hj : j ∈ S.pst m ρ) (hI : j ∈ I) : S.WT (S.nx (S.lk (S.pv (ρ (j - 1))))) := by
  have h0 := W.nb j hI
  have h1 := C.sub j hI
  rw [(C.row.run M).lk_pv (by omega), show j - 1 + 1 = j by omega]
  exact M.wt (mem_pst.1 hj).2

/-- two components with a common side of a triangle are equal -/
theorem eq_of_mem (hi : i ∈ I) (hj : j ∈ I) (h1 : x ∈ S.lobe ρ I t (ρ (i + 1)))
    (h2 : x ∈ S.lobe ρ I t (ρ (j + 1))) : i = j := by
  have e : ∀ i ∈ I, ρ (i + 1) ∈ S.wind ρ I t := fun i hi =>
    C.rho_wind M (W.nb i hi).2.1 (W.nb i hi).2.2.1
  exact W.inj i hi j hj ((C.lobe_eq M (e i hi) h1).symm.trans (C.lobe_eq M (e j hj) h2))

end Windows

/-- **The components at a hub are fragments** (`M_j` and `Q`), if they do not contain the root. -/
theorem Side.of_chain {d' : D} (M : Min r S d k) (R : S.Row z m ρ) (hv : 2 ≤ S.v0 z)
    (hn : Nxt (S.pst m ρ) i j) (hd : d' ∉ S.lobe ρ (S.pst m ρ) ∅ (ρ (i + 1))) :
    S.Side d' (S.lobe ρ (S.pst m ρ) ∅ (ρ (i + 1))) (ρ (i + 1)) (S.pv (ρ (j - 1))) .wall := by
  have C := R.cut M
  have W := M.chain R (by omega)
  have e := W.org_first C hn.1
  refine ⟨C.tset_lobe M, hd, M.chain_exits R (by omega) hn, (W.gates M C hn).2.2, ?_, ?_,
    W.gate_first M C hn.1 hn.1, W.gate_last M C hn.2.1 hn.2.1, ?_, ?_⟩
  · rw [e, Windows.dst_last M C hn.2.1]
  · intro q hq hp
    rw [e]
    exact Windows.quiet M C (Subset.refl _) hq hp
  · intro h1
    rw [e, W.inn_iff M C hn] at h1
    exact W.inner M C M.no_am hn h1
  · intro h1
    rw [e, W.inn_iff M C hn] at h1
    exact W.outer M C M.no_am hn (by omega)

section flag
variable (M : Min r S d k) (f : S.DFlag d c) (R : S.Row (S.target c) m ρ) (hj : j < m)
  (hjJ : ρ j = S.pv (S.nb c))
include M f R hj hjJ

/-- Proposition 5.6(c), second part: the other neighbor `t'` of `t` lies in the
component of the triangle behind the side `p z` of `J`. -/
theorem DFlag.far : S.lk (S.nx c) ∈ S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (j + 1)) := by
  have h := M.glued
  have C := f.cut M R hj hjJ
  have W := f.windows M R hj hjJ
  have hjI : j ∈ insert j (S.pst m ρ) := mem_insert_self _ _
  obtain ⟨j', hn⟩ := exists_nxt hjI
  refine (W.mem_lobe M C hn).2 (Or.inl ⟨f.out_rest M R hj hjJ, ?_⟩)
  have h2 := (W.nb j hjI).2.1
  have e1 : S.org (S.lk (S.nx c)) = S.org (S.pv c) := by rw [h.org_lk f.wt.2.1]; rfl
  have e2 : S.org (S.nx (ρ (j + 1))) = S.org (S.pv c) := by
    have e3 := R.dst_nx M h2
    rw [← e3, f.nx_place M hjJ, f.wt.dst_nb M]
  rw [e1, F, e2]

/-- the only link from a component to `t` is the one from `t'` -/
theorem DFlag.into (hx : x ∈ S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) y) (hl : S.Link x)
    (ht : S.lk x ∈ S.tri c) : x = S.lk (S.nx c) := by
  have h := M.glued
  have C := f.cut M R hj hjJ
  have hb := h.lk2 _ hl.1
  rcases mem_tri.1 ht with e | e | e
  · exact (f.wt.1.1.2 (e ▸ hl.symm h)).elim
  · rw [← e, hb]
  · refine ((Reg.mem_wind.1 (Reg.Cut.lobe_sub hx)).2.1 j (mem_insert_self _ _) ?_).elim
    rw [f.tri_place M hjJ, ← hb, e]
    exact Reg.mem_tri_self

/-- **The set `A` of a reflex pair is a fragment**, if it does not contain the root. -/
theorem Side.of_flag_out (hn : Nxt (insert j (S.pst m ρ)) i j) (hij : i ≠ j)
    (hd : d ∉ S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (i + 1))) :
    S.Side d (S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (i + 1))) (ρ (i + 1))
      (S.lk (S.pv (S.nb c))) (.jout c) := by
  have h := M.glued
  have C := f.cut M R hj hjJ
  have W := f.windows M R hj hjJ
  have hjI : j ∈ insert j (S.pst m ρ) := mem_insert_self _ _
  have hip : i ∈ S.pst m ρ := (mem_insert.1 hn.1).resolve_left hij
  have hnj := W.nb j hjI
  have e := W.org_first C hn.1
  have ey : S.lk (S.pv (S.nb c)) = S.pv (ρ (j - 1)) := by
    rw [← hjJ]
    have := (R.run M).lk_succ h (show j - 1 + 1 < m by omega)
    rwa [show j - 1 + 1 = j by omega] at this
  have g := W.gates M C hn
  rw [← ey] at g
  refine ⟨C.tset_lobe M, hd, ?_, g.2.2, ?_, ?_, W.gate_first M C hip hn.1, ⟨f, ?_, rfl⟩, ?_, ?_⟩
  · refine Subset.antisymm (fun x hx => ?_) (insert_subset g.1 (singleton_subset_iff.2 g.2.1))
    rw [mem_insert, mem_singleton, ey]
    refine (W.ex i j hn x hx).resolve_left fun h1 => hij ?_
    obtain ⟨h2, h3, _⟩ := Reg.mem_exits.1 hx
    rw [f.into M R hj hjJ h2 h3 h1] at h2
    exact W.eq_of_mem M C hn.1 hjI h2 (f.far M R hj hjJ)
  · rw [e, ey, Windows.dst_last M C hn.2.1]
  · intro q hq hp
    rw [e]
    exact Windows.quiet M C (subset_insert _ _) hq hp
  · exact fun h1 => (Reg.mem_wind.1 (Reg.Cut.lobe_sub h1)).2.2 Reg.mem_tri_self
  · intro h1
    rw [e, W.inn_iff M C hn] at h1
    exact W.inner M C M.no_am hn h1
  · intro h1
    rw [e, W.inn_iff M C hn] at h1
    exact W.outer M C M.no_am hn (by omega)

end flag
end Reg
end VertexGuards

/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.ShortBinaryCodes.Proj32Fourier
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! After translating off the origin, a fourth-weight sign contributes
an edge at the two zero positions of its even extension. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Proj32
open Finset

/-- Number of extended rows in the set with a zero at the specified position. -/
def degree (S : Finset Vec) (i : Fin 6) : ℕ :=
  (S.filter fun u => evenRow u i = 0).card

/-- Integer indicator of membership in a set of vectors. -/
def Hits (S : Finset Vec) (u : Vec) : ℤ := if u ∈ S then 1 else 0

/-- Proposed character sum determined by the sets `P` and `W`. -/
def spectrum (P : Finset Vec) (u : Vec) : ℤ :=
  (if u = 0 then 20 else 0) + 8 * Hits P u - 4 * Hits W u

/-- The five standard basis vectors followed by the all-ones vector. -/
def unit (i : Fin 6) : Vec := fun j => if i = 5 ∨ j.castSucc = i then 1 else 0

theorem unit_dot : ∀ i u, dot u (unit i) = evenRow u i := by decide +kernel

theorem W_degree : ∀ i, degree W i = 5 := by decide +kernel

private theorem delta (S : Finset Vec) (x : Vec) :
    ∑ u : Vec, sgn (dot u x) * Hits S u = ∑ u ∈ S, sgn (dot u x) := by
  simp [Hits,mul_ite]

theorem sum_spectrum (P : Finset Vec) (x : Vec) :
    ∑ u : Vec, sgn (dot u x) * spectrum P u =
      20 + 8 * (∑ u ∈ P, sgn (dot u x)) - 4 * (∑ u ∈ W, sgn (dot u x)) := by
  have init : (∑ u : Vec, sgn (dot u x) * (if u = 0 then 20 else 0)) = 20 := by
    simp [mul_ite,dot,sgn]
  have mv (a c : ℤ) (b : ℤ) : a * (b * c) = b * (a * c) := mul_left_comm _ _ _
  simp only [spectrum, mul_sub, mul_add, sum_add_distrib, sum_sub_distrib, init]
  rw [sum_congr rfl (fun u _ => mv _ (Hits P u) 8), ← mul_sum, delta,
    sum_congr rfl (fun u _ => mv _ (Hits W u) 4) , ← mul_sum, delta]

theorem unit_sum (P : Finset Vec) (i : Fin 6) :
    ∑ u ∈ P, sgn (dot u (unit i)) = 2 * (degree P i : ℤ) - P.card := by
  have bit (u : Vec) : sgn (dot u (unit i)) = (if evenRow u i = 0 then 2 else 0) - 1 := by
    rw [unit_dot]
    by_cases h : evenRow u i = 0 <;> simp [sgn,h]
  simp only [bit, sum_sub_distrib,sum_ite,sum_const,nsmul_eq_mul,mul_one,degree]
  ring

theorem get_spectrum (p : Fin 20 → Vec) (hi : Function.Injective p)
    (h2 : ∀ u : Vec, wt (evenRow u) = 2 → wt (fun k => dot u (p k)) = 10)
    (h4 : ∀ u : Vec, wt (evenRow u) = 4 →
      wt (fun k => dot u (p k)) = 8 ∨ wt (fun k => dot u (p k)) = 12) :
    ∃ (t : Vec) (P : Finset Vec), P ⊆ W ∧ P.card = 5 ∧
      (∀ i : Fin 6, degree P i = 0 ∨ degree P i = 2) ∧
      (∀ u : Vec, wave (fun j => p j + t) u = spectrum P u) := by
  have miss : ¬ Function.Surjective p := by
    intro h
    have h' := Fintype.card_le_of_surjective p h
    rw [vec_card,Fintype.card_fin] at h'
    omega
  obtain ⟨t,ht⟩ := not_forall.mp miss
  let q := fun j => p j + t
  have hiq : Function.Injective q := fun _ _ h => hi (add_right_cancel h)
  have zero (k : Fin 20) : (0:Vec) ≠ q k := by
    intro h
    apply ht
    refine ⟨k,?_⟩
    funext i
    have bit : ∀ a b : ZMod 2, 0 = a + b → a = b := by decide
    exact bit _ _ (congrFun h i)
  let P := W.filter fun u => wave q u = 4
  have scale (u : Vec) : wave q u = wave p u ∨ wave q u = -wave p u := by
    dsimp only [q]
    rw [wave_shift]
    by_cases h : dot u t = 0 <;> simp [sgn,h]
  have sw (u : Vec) : wave q u = spectrum P u := by
    simp only [spectrum, Hits, P, mem_filter, memW]
    rcases weight_cases u with h|h|h|h
    · subst u
      simp [wt_zero,wave_zero]
    · subst u
      have h6z := h6 p hi h2 h4 allOne wt_allOne
      rcases scale allOne with h|h <;> rw [h,wave_eq,h6z] <;> norm_num [wt_allOne,allOne_ne]
    · have hn : u ≠ 0 := by rintro rfl; rw [wt_zero] at h; contradiction
      rcases scale u with hs|hs <;> rw [hs,wave_eq,h2 u h] <;> norm_num [hn,h]
    · have hn : u ≠ 0 := by rintro rfl; rw [wt_zero] at h; contradiction
      have choice : wave q u = 4 ∨ wave q u = -4 := by
        have hh := h4 u h
        have eq := wave_eq p u
        have bound := scale u
        omega
      rcases choice with hh|hh <;> norm_num [hn,h,hh]
  have pc : P.card = 5 := by
    have at0 := at_missing q 0 zero
    simp_rw [sw] at at0
    rw [sum_spectrum] at at0
    simp [dot,sgn,W_card] at at0
    omega
  refine ⟨t,P,filter_subset _ _,pc,?_,sw⟩
  intro i
  have hv : (∑ u : Vec, sgn (dot u (unit i)) * wave q u) = 0 ∨
      (∑ u : Vec, sgn (dot u (unit i)) * wave q u) = 32 := by
    by_cases h : ∃ j, q j = unit i
    · obtain ⟨j,hj⟩ := h
      exact Or.inr (hj ▸ at_point q hiq j)
    · exact Or.inl (at_missing q _ (fun j hj => h ⟨j, hj.symm⟩))
  simp_rw [sw,sum_spectrum,unit_sum,W_degree,W_card,pc] at hv
  omega

/-! A fourth-weight row is indexed by the unordered pair of its two
zero positions.  The graph of positive coefficients has five edges. -/

/-- The first five bits of a row with zeros at the given endpoints and ones elsewhere. -/
def edgeRow (i j : Fin 6) : Vec :=
  fun k => if k.castSucc = i ∨ k.castSucc = j then 0 else 1

theorem edge_comm (i j : Fin 6) : edgeRow i j = edgeRow j i := by
  funext k
  simp [edgeRow,or_comm]

theorem edge_zero : ∀ i j, i ≠ j → ∀ k,
    evenRow (edgeRow i j) k = 0 ↔ k = i ∨ k = j := by decide +kernel

theorem edge_inj (i j k : Fin 6) (ij : i ≠ j) (ik : i ≠ k)
    (h : edgeRow i j = edgeRow i k) : j = k := by
  have z := (edge_zero i j ij j).mpr (Or.inr rfl)
  rw [h,edge_zero i k ik j] at z
  exact z.resolve_left (Ne.symm ij)

theorem edge_exists : ∀ u ∈ W, ∀ i, evenRow u i = 0 →
    ∃ j, i ≠ j ∧ edgeRow i j = u := by decide +kernel

/-- Positions with positive degree. -/
def active (P : Finset Vec) : Finset (Fin 6) := univ.filter fun i => degree P i ≠ 0

theorem active_card (P : Finset Vec) (ps : P ⊆ W) (pc : P.card = 5)
    (pd : ∀ i, degree P i = 0 ∨ degree P i = 2) : (active P).card = 5 := by
  have two (u : Vec) (hu : u ∈ P) : ∑ i, (if evenRow u i = 0 then 1 else 0 : ℕ) = 2 := by
    have h := card_filter_add_card_filter_not (s := univ) (fun i => evenRow u i = 0)
    have hh := (memW u).mp (ps hu)
    rw [card_univ,Fintype.card_fin] at h
    change (univ.filter fun i => evenRow u i = 0).card + wt (evenRow u) = 6 at h
    rw [hh] at h
    simp only [sum_boole,Nat.cast_id]
    omega
  have ds (i : Fin 6) : degree P i = ∑ u ∈ P, if evenRow u i = 0 then 1 else 0 := by
    simp [degree]
  have sumall : ∑ i, degree P i = 10 := by
    simp_rw [ds]
    rw [sum_comm, sum_congr rfl two]
    simp [pc]
  have part (i : Fin 6) : degree P i = if degree P i ≠ 0 then 2 else 0 := by
    rcases pd i with h|h <;> simp [h]
  rw [sum_congr rfl (fun i _ => part i), ← sum_filter,sum_const,smul_eq_mul] at sumall
  change (active P).card * 2 = 10 at sumall
  omega

/-- Distinct endpoints whose associated row belongs to the given set. -/
def Edge (P : Finset Vec) (i j : Fin 6) : Prop := i ≠ j ∧ edgeRow i j ∈ P

theorem Edge.symm {P : Finset Vec} {i j : Fin 6} (h : Edge P i j) : Edge P j i :=
  ⟨h.1.symm, by rw [edge_comm]; exact h.2⟩

theorem Edge.mem {P : Finset Vec} {i j : Fin 6} (h : Edge P i j) : i ∈ active P := by
  refine mem_filter.mpr ⟨mem_univ _, Nat.ne_of_gt (card_pos.mpr ⟨edgeRow i j,?_⟩)⟩
  exact mem_filter.mpr ⟨h.2,(edge_zero _ _ h.1 _).mpr (Or.inl rfl)⟩

theorem neighbours {P : Finset Vec} (ps : P ⊆ W)
    (pd : ∀ i, degree P i = 0 ∨ degree P i = 2) {i : Fin 6} (hi : i ∈ active P) :
    ∃ j k, j ≠ k ∧ ∀ l, Edge P i l ↔ l = j ∨ l = k := by
  have hd : degree P i = 2 := (pd i).resolve_left (mem_filter.mp hi).2
  obtain ⟨u,v,hn,hs⟩ := card_eq_two.mp hd
  have hu : u ∈ P.filter (fun u => evenRow u i = 0) := by rw [hs];simp
  have hv : v ∈ P.filter (fun u => evenRow u i = 0) := by rw [hs];simp
  obtain ⟨hu,huz⟩ := mem_filter.mp hu
  obtain ⟨hv,hvz⟩ := mem_filter.mp hv
  obtain ⟨j,ij,rfl⟩ := edge_exists u (ps hu) i huz
  obtain ⟨k,ik,rfl⟩ := edge_exists v (ps hv) i hvz
  refine ⟨j,k,fun h => hn (congrArg _ h),fun l => ⟨fun hl => ?_, ?_⟩⟩
  · have h : edgeRow i l ∈ P.filter fun u => evenRow u i = 0 :=
      mem_filter.mpr ⟨hl.2,(edge_zero i l hl.1 i).mpr (Or.inl rfl)⟩
    rw [hs,mem_insert,mem_singleton] at h
    exact h.imp (edge_inj _ _ _ hl.1 ij) (edge_inj _ _ _ hl.1 ik)
  · rintro (rfl|rfl)
    · exact ⟨ij,hu⟩
    · exact ⟨ik,hv⟩

private theorem no_three {P : Finset Vec} (ps : P ⊆ W)
    (pd : ∀ i, degree P i = 0 ∨ degree P i = 2)
    {a b c d : Fin 6} (ab : Edge P a b) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ¬ (Edge P a c ∧ Edge P a d) := by
  obtain ⟨j,k,_,hf⟩ := neighbours ps pd ab.mem
  rintro ⟨ac,ad⟩
  have hb := (hf b).mp ab
  have hc := (hf c).mp ac
  have hd := (hf d).mp ad
  grind only

private theorem two_of_three {P : Finset Vec} (ps : P ⊆ W)
    (pd : ∀ i, degree P i = 0 ∨ degree P i = 2)
    {a b c d : Fin 6} (ha : a ∈ active P)
    (hs : ∀ z, Edge P a z → z = b ∨ z = c ∨ z = d) :
    (Edge P b a ∧ Edge P c a) ∨ (Edge P b a ∧ Edge P d a) ∨
      (Edge P c a ∧ Edge P d a) := by
  obtain ⟨x,y,hn,hf⟩ := neighbours ps pd ha
  have hx := (hf x).mpr (Or.inl rfl)
  have hy := (hf y).mpr (Or.inr rfl)
  have lx := hs x hx
  have ly := hs y hy
  have ex := hx.symm
  have ey := hy.symm
  grind only

private theorem draw (P : Finset Vec) (ps : P ⊆ W) (pc : P.card = 5)
    (pd : ∀ i, degree P i = 0 ∨ degree P i = 2) :
    ∃ a b d e c, active P = {a,b,d,e,c} ∧
      Edge P a b ∧ Edge P b d ∧ Edge P d e ∧ Edge P e c ∧ Edge P c a := by
  have hc := active_card P ps pc pd
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (active P).card by omega)
  obtain ⟨b,c,bc,hf⟩ := neighbours ps pd ha
  have ab := (hf b).mpr (Or.inl rfl)
  have ac := (hf c).mpr (Or.inr rfl)
  have hab := ab.1
  have hac := ac.1
  have hb : b ∈ (active P).erase a := mem_erase.mpr ⟨hab.symm,ab.symm.mem⟩
  have hc' : c ∈ ((active P).erase a).erase b :=
    mem_erase.mpr ⟨bc.symm,mem_erase.mpr ⟨hac.symm,ac.symm.mem⟩⟩
  have cr : ((((active P).erase a).erase b).erase c).card = 2 := by
    rw [card_erase_of_mem hc',card_erase_of_mem hb,card_erase_of_mem ha,hc]
  obtain ⟨d,e,de,rem⟩ := card_eq_two.mp cr
  have hd : d ∈ (((active P).erase a).erase b).erase c := by simp [rem]
  have he : e ∈ (((active P).erase a).erase b).erase c := by simp [rem]
  simp only [mem_erase] at hd he
  have act : active P = {a,b,c,d,e} := by
    rw [← rem,insert_erase hc',insert_erase hb,insert_erase ha]
  have full (i) (h : i ∈ active P) : i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e := by
    simpa only [act,mem_insert,mem_singleton] using h
  have od := two_of_three ps pd (a := d) (b := b) (c := c) (d := e) hd.2.2.2 (by
    intro z hz
    have hz' := full z hz.symm.mem
    have nz := hz.1
    have ne : z ≠ a := by
      rintro rfl
      exact ((hf d).mp hz.symm).elim hd.2.1 hd.1
    grind only)
  have oe := two_of_three ps pd (a := e) (b := b) (c := c) (d := d) he.2.2.2 (by
    intro z hz
    have hz' := full z hz.symm.mem
    have nz := hz.1
    have ne : z ≠ a := by
      rintro rfl
      exact ((hf e).mp hz.symm).elim he.2.1 he.1
    grind only)
  have nb := no_three ps pd ab.symm hd.2.2.1.symm he.2.2.1.symm de
  have nc := no_three ps pd ac.symm hd.2.2.1.symm he.2.2.1.symm de
  have forced : (Edge P b d ∧ Edge P d e ∧ Edge P c e) ∨
      (Edge P b e ∧ Edge P e d ∧ Edge P c d) := by grind only
  rcases forced with ⟨bd,ed,ce⟩|⟨be,de,cd⟩
  · exact ⟨a,b,d,e,c,by rw [act];ext i;simp only [mem_insert,mem_singleton];grind only,
      ab,bd,ed,ce.symm,ac.symm⟩
  · exact ⟨a,b,e,d,c,by rw [act];ext i;simp only [mem_insert,mem_singleton];grind only,
      ab,be,de,cd.symm,ac.symm⟩

private theorem complete {a b c d e : Fin 6} (hs : ({a, b, c, d, e} : Finset _).card = 5) :
    ∃ σ : Equiv.Perm (Fin 6), σ 0 = a ∧ σ 1 = b ∧ σ 2 = c ∧ σ 3 = d ∧ σ 4 = e := by
  have sub : ({a,b,c,d,e} : Finset _) ⊆ univ := subset_univ _
  have hc : (univ \ ({a,b,c,d,e} : Finset _)).card = 1 := by
    rw [card_sdiff_of_subset sub,hs,card_univ,Fintype.card_fin]
  obtain ⟨z,hz⟩ := card_eq_one.mp hc
  let f : Fin 6 → Fin 6 := ![a,b,c,d,e,z]
  have surj : Function.Surjective f := by
    intro i
    by_cases h : i ∈ ({a,b,c,d,e} : Finset _)
    · simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
    · have := mem_sdiff.mpr ⟨mem_univ _,h⟩
      rw [hz,mem_singleton] at this
      exact ⟨5,this.symm⟩
  exact ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp surj),rfl,rfl,rfl,rfl,rfl⟩

/-- The five rows associated with the cycle through positions zero to four. -/
def pentagon : Finset Vec := {edgeRow 0 1,edgeRow 1 2,edgeRow 2 3,edgeRow 3 4,edgeRow 4 0}

theorem pentagon_card : pentagon.card = 5 := by decide +kernel

theorem cycle (P : Finset Vec) (ps : P ⊆ W) (pc : P.card = 5)
    (pd : ∀ i, degree P i = 0 ∨ degree P i = 2) :
    ∃ σ : Equiv.Perm (Fin 6), edgeRow (σ 0) (σ 1) ∈ P ∧ edgeRow (σ 1) (σ 2) ∈ P ∧
      edgeRow (σ 2) (σ 3) ∈ P ∧ edgeRow (σ 3) (σ 4) ∈ P ∧ edgeRow (σ 4) (σ 0) ∈ P := by
  obtain ⟨a,b,c,d,e,hs,ab,bc,cd,de,ea⟩ := draw P ps pc pd
  have hc := active_card P ps pc pd
  rw [hs] at hc
  obtain ⟨σ,e0,e1,e2,e3,e4⟩ := complete hc
  refine ⟨σ,?_⟩
  rw [e0,e1,e2,e3,e4]
  exact ⟨ab.2,bc.2,cd.2,de.2,ea.2⟩

end LeanPool.ShortBinaryCodes.General.Proj32

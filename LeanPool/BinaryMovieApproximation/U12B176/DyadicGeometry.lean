/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B176.NativeStationary
public import Mathlib.Data.Set.Card.Arithmetic

/-! A retained first event persists under dyadic refinement, because
it is the same true physical jump with the same left state. Each actual
directed jump is eventually retained. -/

@[expose] public section
namespace U12B176
open A62U12.Ideal A62U12.Path U12B172 Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
/-- Times strictly inside the unit interval with an actual jump from `x` to `e`. -/
def jumpSet (f : RegularPath X) (x e : X) : Set ℝ :=
  {t | t∈Ioo 0 1 ∧ Jump f x e t}

open scoped Classical in
omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem jump_locally_isolated (f : RegularPath X) (x e : X) (t : ℝ) :
    ∃ a b, t∈Ioo a b ∧ ∀ s∈Ioo a b,Jump f x e s→s=t := by
  obtain ⟨⟨b,tb,br⟩,a,at',y,al⟩:=f.property t
  refine ⟨a,b,⟨at',tb⟩,?_⟩
  intro s hs js
  have bad (L : ℝ) (Ls : L<s) (v : X) (con : ∀ u,L<u→u<s→f.val u=v) (ev : f.val s=v) : False := by
    obtain ⟨ne,es,l,lt,pre⟩ := js
    let p := (max L l+s)/2
    have hs0 : max L l<s := max_lt Ls lt
    have a : max L l<p := by dsimp [p];linarith
    have b : p<s := by dsimp [p];linarith
    exact ne ((pre p ((le_max_right ..).trans_lt a) b).symm.trans
      ((con p ((le_max_left ..).trans_lt a) b).trans (ev.symm.trans es)))
  rcases lt_trichotomy s t with h|h|h
  · exact (bad a hs.1 y (fun u au us=>al u au (us.trans h)) (al s hs.1 h)).elim
  · exact h
  · exact (bad t h (f.val t) (fun u tu us=>br u tu.le (us.trans hs.2)) (br s h.le hs.2)).elim

open scoped Classical in
omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem finite_jumpSet (f : RegularPath X) (x e : X) : (jumpSet f x e).Finite := by
  choose a b self iso using jump_locally_isolated f x e
  obtain ⟨F,hF⟩:=isCompact_Icc (a:=0) (b:=1) |>.elim_finite_subcover (fun t=>Ioo (a t) (b t))
    (fun _=>isOpen_Ioo) (fun t _=>mem_iUnion.mpr ⟨t,self t⟩)
  refine F.finite_toSet.subset ?_
  intro t ht
  have v := hF (Ioo_subset_Icc_self ht.1)
  obtain ⟨s,hs⟩ := mem_iUnion.mp v
  obtain ⟨hf,hm⟩ := mem_iUnion.mp hs
  exact (iso s t hm ht.2).symm ▸ hf

open scoped Classical in
/-- Width of one cell in the level-`n` dyadic partition of the unit interval. -/
def mesh (n : ℕ) : ℝ := 1/(2:ℝ)^n
open scoped Classical in
/-- Left endpoint of dyadic cell `i` at refinement level `n`. -/
def beginning (n i : ℕ) : ℝ := (i:ℝ)*mesh n
open scoped Classical in
/-- Right endpoint of dyadic cell `i` at refinement level `n`. -/
def ending (n i : ℕ) : ℝ := beginning n i+mesh n

open scoped Classical in
theorem mesh_pos (n : ℕ) : 0<mesh n := by unfold mesh; positivity

open scoped Classical in
theorem ending_next (n i : ℕ) : ending n i=beginning n (i+1) := by
  simp only [beginning,ending,Nat.cast_add,Nat.cast_one]
  ring

open scoped Classical in
theorem begin_left (n i : ℕ) : beginning (n+1) (2*i)=beginning n i := by
  simp [beginning,mesh,pow_succ]
  ring

open scoped Classical in
theorem begin_right (n i : ℕ) : beginning (n+1) (2*i+1)=ending (n+1) (2*i) :=
  (ending_next ..).symm

open scoped Classical in
theorem end_right (n i : ℕ) : ending (n+1) (2*i+1)=ending n i := by
  rw [ending_next,ending_next,show 2*i+1+1=2*(i+1) by omega,begin_left]

open scoped Classical in
theorem mesh_lim : Tendsto mesh atTop (𝓝 0) := by
  unfold mesh
  simp only [one_div,←inv_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

open scoped Classical in
/-- No jump of the indicated directed type occurs at a dyadic left endpoint. -/
def Good (f : RegularPath X) (x e : X) : Prop :=
  ∀ n i,¬Jump f x e (beginning n i)

open scoped Classical in
/-- Union of the directed first-jump times retained from the open dyadic cells. -/
def retained (f : RegularPath X) (x e : X) (n : ℕ) : Set ℝ :=
  ⋃ i : Fin (2^n), {t | First f (beginning n i.val) (ending n i.val) x e t}

open scoped Classical in
omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem retained_subset (f : RegularPath X) (x e : X) (n : ℕ) :
    retained f x e n⊆jumpSet f x e := by
  intro t ht
  obtain ⟨i,hi⟩:=mem_iUnion.mp ht
  have a0 : 0≤beginning n i.val := mul_nonneg (Nat.cast_nonneg _) (mesh_pos n).le
  have ib : ((i.val+1 : ℕ):ℝ)≤(2:ℝ)^n := by exact_mod_cast i.isLt
  have b1 : ending n i.val≤1 := by
    rw [ending_next,beginning,mesh]
    have h : 0<(2:ℝ)^n := by positivity
    rwa [mul_one_div,div_le_one h]
  exact ⟨⟨a0.trans_lt hi.1.1,hi.1.2.trans_le b1⟩,first_is_jump hi⟩

open scoped Classical in
omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem retained_step {f : RegularPath X} {x e : X} (g : Good f x e) (n : ℕ) :
    retained f x e n⊆retained f x e (n+1) := by
  intro t ht
  obtain ⟨i,hi⟩:=mem_iUnion.mp ht
  let j := i.val
  let d := beginning (n+1) (2*j+1)
  have nt : t≠d := by
    intro ht
    apply g (n+1) (2*j+1)
    change Jump f x e d
    rw [←ht]
    exact first_is_jump hi
  have il : 2*j<2^(n+1) := by rw [pow_succ]; have h:=i.isLt; change j<2^n at h; omega
  have ir : 2*j+1<2^(n+1) := by rw [pow_succ]; have h:=i.isLt; change j<2^n at h; omega
  rcases lt_or_gt_of_ne nt with h|h
  · apply mem_iUnion.mpr
    refine ⟨⟨2*j,il⟩,?_⟩
    change First f (beginning (n+1) (2*j)) (ending (n+1) (2*j)) x e t
    rw [begin_left,←begin_right]
    exact first_restrict hi le_rfl hi.1.1 h
  · apply mem_iUnion.mpr
    refine ⟨⟨2*j+1,ir⟩,?_⟩
    change First f d (ending (n+1) (2*j+1)) x e t
    rw [end_right]
    have ad : beginning n j≤d := by
      change beginning n j≤beginning (n+1) (2*j+1)
      rw [begin_right,ending,begin_left]
      exact le_add_of_nonneg_right (mesh_pos _).le
    exact first_restrict hi ad h hi.1.2

open scoped Classical in
theorem dyad_locate {t : ℝ} (ht : t ∈ Ioo 0 1) (n : ℕ) :
    ∃ i : Fin (2^n),beginning n i.val≤t ∧ t<ending n i.val := by
  let k : ℝ := (2:ℝ)^n
  have k0 : 0<k := by positivity
  let j := ⌊t*k⌋₊
  have z : 0≤t*k := mul_nonneg ht.1.le k0.le
  have le : (j:ℝ)≤t*k := Nat.floor_le z
  have lt : t*k<(j:ℝ)+1 := Nat.lt_floor_add_one _
  have jk : (j:ℝ)<k := le.trans_lt (by simpa using mul_lt_mul_of_pos_right ht.2 k0)
  change (j:ℝ)<(2:ℝ)^n at jk
  have jn : j<2^n := by exact_mod_cast jk
  refine ⟨⟨j,jn⟩,?_⟩
  change beginning n j≤t ∧ t<ending n j
  rw [ending_next]
  simp only [beginning,mesh,Nat.cast_add,Nat.cast_one,mul_one_div]
  exact ⟨(div_le_iff₀ k0).mpr le,(lt_div_iff₀ k0).mpr lt⟩

open scoped Classical in
omit [DecidableEq X] [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem all_jumps_eventually {f : RegularPath X} {x e : X} (g : Good f x e) :
    ∀ᶠ n in atTop,retained f x e n=jumpSet f x e := by
  classical
  have ind (t : ℝ) (h : t∈jumpSet f x e) : ∀ᶠ n in atTop,t∈retained f x e n := by
    obtain ⟨ne,fe,a,at',pre⟩:=h.2
    filter_upwards [mesh_lim.eventually (Iio_mem_nhds (sub_pos.mpr at'))] with n hn
    obtain ⟨i,lo,hi⟩ := dyad_locate h.1 n
    have al : a<beginning n i.val := by unfold ending at hi; linarith
    have st : beginning n i.val<t :=
      lo.lt_of_ne (fun e0=>g n i.val (e0.symm ▸ h.2))
    exact mem_iUnion.mpr ⟨i,⟨⟨st,hi⟩,pre _ al st,ne,fe,
      fun s hs st'=>pre s (al.trans hs) st'⟩⟩
  filter_upwards [(eventually_all_finite (finite_jumpSet f x e)).mpr ind] with n hn
  exact (retained_subset f x e n).antisymm hn

end
end U12B176

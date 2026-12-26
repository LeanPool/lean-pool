/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B176.DyadicGeometry

/-! For the actual binary endpoint grid, not a grid reporting hidden
first jumps: each observed upcrossing belongs to a different physical
upcrossing; eventually the two counts coincide path by path. -/

@[expose] public section
namespace U12B206
open Set Filter MeasureTheory U12B176 U12B172 A62U12.Ideal A62U12.Path
open scoped Topology ENNReal
noncomputable section


/-- Regular Boolean-valued trajectory on the real line. -/
abbrev Film := RegularPath Bool

theorem first_change_Ioc {f : Film} {a b : ℝ} (ab : a < b) (bb : f.val b ≠ f.val a) :
    ∃ t∈Ioc a b,Jump f (f.val a) (f.val b) t := by
  obtain ⟨t,e,ht⟩ := first_exists_mismatch (f:=f) (b:=b+1) rfl
    ⟨b,⟨ab,lt_add_of_pos_right _ zero_lt_one⟩,bb⟩
  have et : e=f.val b := by
    have hne := ht.2.2.1
    generalize f.val a=u at bb hne
    generalize f.val b=v at bb
    cases u <;> cases v <;> cases e <;> simp_all
  have tb : t≤b := le_of_not_gt fun bt=>bb (ht.2.2.2.2 _ ab bt)
  exact ⟨t,⟨ht.1.1,tb⟩,et ▸ first_is_jump ht⟩

theorem jump_previous_state {f : Film} {x e : Bool} {a t : ℝ}
    (jt : Jump f x e t) (at' : a < t)
    (one : ∀ s ∈ Ioc a t, ∀ u v, Jump f u v s → s = t) : f.val a=x := by
  obtain ⟨_,_,l,lt,pre⟩:=jt
  let w := (max a l+t)/2
  have mt : max a l<t := max_lt at' lt
  have aw : a<w := (le_max_left a l).trans_lt (by dsimp [w];linarith)
  have lw : l<w := (le_max_right a l).trans_lt (by dsimp [w];linarith)
  have wt : w<t := by dsimp [w];linarith
  have fw : f.val w=x := pre _ lw wt
  by_contra hn
  obtain ⟨s,hs,hj⟩ := first_change_Ioc (f:=f) aw (fun v=>hn (v.symm.trans fw))
  exact hs.2.not_gt (by rw [one s ⟨hs.1,hs.2.trans wt.le⟩ _ _ hj];exact wt)

theorem singleton_cell_endpoints {f : Film} {x e : Bool} {a b t : ℝ}
    (jt : Jump f x e t) (ht : t ∈ Ioc a b)
    (one : ∀ s ∈ Ioc a b, ∀ u v, Jump f u v s → s = t) :
    f.val a=x ∧ f.val b=e := by
  refine ⟨jump_previous_state jt ht.1 (fun s hs u v h=>one s ⟨hs.1,hs.2.trans ht.2⟩ u v h),?_⟩
  rcases ht.2.eq_or_lt with rfl|tb
  · exact jt.2.1
  · by_contra ne
    obtain ⟨s,hs,hj⟩ := first_change_Ioc (f:=f) tb (jt.2.1 ▸ ne)
    exact hs.1.ne (one s ⟨ht.1.trans hs.1,hs.2⟩ _ _ hj).symm

/-- All jump times of the film in the interval `(a, b]`. -/
def allJumps (f : Film) (a b : ℝ) := {t∈Ioc a b | ∃ x e,Jump f x e t}
/-- Times of false-to-true jumps of the film in `(a, b]`. -/
def upJumps (f : Film) (a b : ℝ) := {t∈Ioc a b | Jump f false true t}

theorem allJumps_finite (f : Film) (a b : ℝ) : (allJumps f a b).Finite := by
  choose c d mem iso using fun t=>show
      ∃ c d,t∈Ioo c d ∧ ∀ s∈Ioo c d,∀ x e,Jump f x e s→s=t by
    obtain ⟨⟨R,tR,hr⟩,L,Lt,y,hl⟩ := f.property t
    refine ⟨L,R,⟨Lt,tR⟩,?_⟩
    intro s hs x e he
    obtain ⟨ne,fs,l,ls,pre⟩:=he
    have no (v : Bool) (p : ℝ) (ps : p<s)
        (const : ∀ k∈Ioc p s,f.val k=v) : False := by
      let z := (max p l+s)/2
      have q : max p l<s := max_lt ps ls
      have zz : max p l<z := by dsimp [z];linarith
      have zs : z<s := by dsimp [z];linarith
      exact ne ((pre z ((le_max_right ..).trans_lt zz) zs).symm.trans
        ((const z ⟨(le_max_left ..).trans_lt zz,zs.le⟩).trans
          ((const s ⟨ps,le_rfl⟩).symm.trans fs)))
    rcases lt_trichotomy s t with h|h|h
    · exact (no y L hs.1 (fun k hk=>hl k hk.1 (hk.2.trans_lt h))).elim
    · exact h
    · exact (no (f.val t) t h (fun k hk=>hr k hk.1.le (hk.2.trans_lt hs.2))).elim
  obtain ⟨F,hF⟩:=isCompact_Icc (a:=a) (b:=b) |>.elim_finite_subcover (fun t=>Ioo (c t) (d t))
    (fun _=>isOpen_Ioo) (fun t _=>mem_iUnion.mpr ⟨t,mem t⟩)
  refine F.finite_toSet.subset ?_
  intro s hs
  obtain ⟨t,ht⟩ := mem_iUnion.mp (hF ⟨hs.1.1.le,hs.1.2⟩)
  obtain ⟨hm,ht⟩ := mem_iUnion.mp ht
  obtain ⟨x,e,hj⟩:=hs.2
  exact (iso t s ht x e hj).symm ▸ hm

theorem upJumps_finite (f : Film) (a b : ℝ) : (upJumps f a b).Finite :=
  (allJumps_finite f a b).subset (fun _ ht=>⟨ht.1,_,_,ht.2⟩)

theorem cell_disjoint (n : ℕ) {i j : ℕ} (ij : i < j) :
    Disjoint (Ioc (beginning n i) (ending n i)) (Ioc (beginning n j) (ending n j)) := by
  have le : ending n i≤beginning n j := by
    rw [ending_next]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ij) (mesh_pos n).le
  exact Set.disjoint_left.mpr fun t hi hj=>hj.1.not_ge (hi.2.trans le)

theorem bounds_cell (n : ℕ) (i : Fin (2 ^ n)) :
    Ioc (beginning n i.val) (ending n i.val)⊆Ioc (0:ℝ) 1 := by
  intro t ht
  refine ⟨(mul_nonneg (Nat.cast_nonneg _) (mesh_pos n).le).trans_lt ht.1,ht.2.trans ?_⟩
  rw [ending_next,beginning,mesh,mul_one_div,div_le_one (by positivity)]
  exact_mod_cast i.isLt

theorem locate_Ioc {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (n : ℕ) :
    ∃ i : Fin (2^n),t∈Ioc (beginning n i.val) (ending n i.val) := by
  let q := (2:ℝ)^n
  let N := ⌈t*q⌉₊
  have qp : 0<q := by positivity
  have p : 0<t*q := mul_pos ht.1 qp
  have hp : 0<N := Nat.ceil_pos.mpr p
  have ub : N≤2^n := Nat.ceil_le.mpr (by
    simpa [q] using mul_le_mul_of_nonneg_right ht.2 qp.le)
  have hN : N-1+1=N := by omega
  refine ⟨⟨N-1,by omega⟩,?_⟩
  change beginning n (N-1)<t ∧ t≤ending n (N-1)
  rw [ending_next,hN]
  simp only [beginning,mesh,mul_one_div]
  have lo : ((N-1:ℕ):ℝ)<t*q := by
    have v := Nat.ceil_lt_add_one p.le
    have w : ((N-1:ℕ):ℝ)+1=N := by exact_mod_cast hN
    linarith
  exact ⟨(div_lt_iff₀ qp).mpr lo,(le_div_iff₀ qp).mpr (Nat.le_ceil _)⟩

/-- Dyadic cells whose left endpoint reads false and whose right endpoint reads true. -/
def gridUp (f : Film) (n : ℕ) : Finset (Fin (2^n)) :=
  Finset.univ.filter (fun i=>f.val (beginning n i.val)=false ∧ f.val (ending n i.val)=true)

theorem gridUp_cell (f : Film) (n : ℕ) {i : Fin (2 ^ n)} (hi : i ∈ gridUp f n) :
    ∃ t∈Ioc (beginning n i.val) (ending n i.val),Jump f false true t := by
  have hv := (Finset.mem_filter.mp hi).2
  have aa : beginning n i.val<ending n i.val := by unfold ending;linarith [mesh_pos n]
  have bb : f.val (ending n i.val)≠f.val (beginning n i.val) := by simp [hv.1,hv.2]
  simpa [hv.1,hv.2] using first_change_Ioc (f:=f) aa bb

theorem upCount_dominated (f : Film) (n : ℕ) :
    (gridUp f n).card≤(upJumps f 0 1).ncard := by
  let F := gridUp f n
  let T := upJumps f 0 1
  have h (i : F) := gridUp_cell f n i.property
  let g (i : F) : T :=
    ⟨Classical.choose (h i),bounds_cell n _ (Classical.choose_spec (h i)).1,
        (Classical.choose_spec (h i)).2⟩
  have inj : Function.Injective g := by
    intro i j eq
    by_contra ne
    have ij : (i:Fin (2^n)) ≠ j := fun v=>ne (Subtype.ext v)
    have e := congrArg Subtype.val eq
    have mi := (Classical.choose_spec (h i)).1
    have mj := (Classical.choose_spec (h j)).1
    change Classical.choose (h i)=Classical.choose (h j) at e
    rw [←e] at mj
    rcases lt_or_gt_of_ne ij with hl|hr
    · exact Set.disjoint_left.mp (cell_disjoint n hl) mi mj
    · exact Set.disjoint_left.mp (cell_disjoint n hr) mj mi
  let :=  (upJumps_finite f 0 1).fintype
  have le := Fintype.card_le_of_injective g inj
  have nv : Fintype.card T=T.ncard := (Set.ncard_eq_toFinset_card _ (upJumps_finite f 0 1) |>.trans
    (Set.Finite.card_toFinset _)).symm
  rw [←nv]
  exact (Fintype.card_coe F ▸ le)

theorem allJumps_isolated (f : Film) (t : ℝ) :
    ∃ a b,t∈Ioo a b ∧ ∀ s∈Ioo a b,∀ x e,Jump f x e s→s=t := by
  classical
  have h (p : Bool×Bool) := jump_locally_isolated f p.1 p.2 t
  choose a b ht iso using h
  let T : Set ℝ := ⋂ p : Bool×Bool,Ioo (a p) (b p)
  have tn : T∈𝓝 t := Filter.iInter_mem.mpr (fun p=>Ioo_mem_nhds (ht p).1 (ht p).2)
  obtain ⟨d,dp,hd⟩ := Metric.mem_nhds_iff.mp tn
  refine ⟨t-d,t+d,⟨by linarith,by linarith⟩,?_⟩
  intro s hs x e hj
  have hm : s∈Metric.ball t d := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  exact iso (x,e) s (mem_iInter.mp (hd hm) (x,e)) hj

theorem resolved_tick (f : Film) {t : ℝ} {x e : Bool} (jt : Jump f x e t) :
    ∀ᶠ n in atTop,∀ a b, a<t→t≤b→b-a≤mesh n →
      f.val a=x ∧ f.val b=e ∧ ∀ s∈Ioc a b,∀ u v,Jump f u v s→s=t := by
  obtain ⟨l,r,ht,iso⟩:=allJumps_isolated f t
  have k : 0<min (t-l) (r-t) := lt_min (by linarith [ht.1]) (by linarith [ht.2])
  filter_upwards [mesh_lim.eventually (Iio_mem_nhds k)] with n hn a b at' tb h
  have m := lt_min_iff.mp hn
  have cell (s : ℝ) (hs : s∈Ioc a b) : s∈Ioo l r := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have one (s : ℝ) (hs : s∈Ioc a b) (u v : Bool) (hj : Jump f u v s) :=
    iso s (cell s hs) u v hj
  exact ⟨(singleton_cell_endpoints jt ⟨at',tb⟩ one).1,
    (singleton_cell_endpoints jt ⟨at',tb⟩ one).2,one⟩

theorem dyadic_count_eventually_exact (f : Film) :
    ∀ᶠ n in atTop,(gridUp f n).card=(upJumps f 0 1).ncard := by
  let T := upJumps f 0 1
  have ft : T.Finite := upJumps_finite f 0 1
  have resolved : ∀ᶠ n in atTop,∀ t∈T,∀ a b,a<t→t≤b→b-a≤mesh n →
      f.val a=false ∧ f.val b=true ∧ ∀ s∈Ioc a b,∀ u v,Jump f u v s→s=t :=
    (eventually_all_finite ft).mpr (fun _ ht=>resolved_tick f ht.2)
  filter_upwards [resolved] with n hn
  apply le_antisymm (upCount_dominated f n)
  let :=  ft.fintype
  have H (t : T) := locate_Ioc t.property.1 n
  have gMem (t : T) : Classical.choose (H t)∈gridUp f n := by
    have s := Classical.choose_spec (H t)
    have v := hn t t.property _ _ s.1 s.2 (by unfold ending; linarith)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,v.1,v.2.1⟩
  let g (t : T) : ↥(gridUp f n) := ⟨Classical.choose (H t),gMem t⟩
  have inj : Function.Injective g := by
    intro u v eq
    have hu := Classical.choose_spec (H u)
    have hv := Classical.choose_spec (H v)
    have e := congrArg Subtype.val eq
    change Classical.choose (H u)=Classical.choose (H v) at e
    rw [←e] at hv
    have a := hn u u.property _ _ hu.1 hu.2 (by unfold ending; linarith)
    exact Subtype.ext (a.2.2 _ hv _ _ v.property.2).symm
  have le := Fintype.card_le_of_injective g inj
  have nv : Fintype.card T=T.ncard := (Set.ncard_eq_toFinset_card _ ft |>.trans
    (Set.Finite.card_toFinset _)).symm
  change T.ncard≤(gridUp f n).card
  rw [←nv,←Fintype.card_coe]
  exact le

end
end U12B206

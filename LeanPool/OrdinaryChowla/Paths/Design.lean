/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paths.Layers
public import LeanPool.OrdinaryChowla.Paths.Prune

/-! # A layered subgraph stable under arbitrary cumulative deletions -/

@[expose] public section
noncomputable section

/-! ## Cumulative pruning without loss at each stage

Keep two kernels. T is the fixed original kernel and G has undergone only
external deletions. The vertices in R were removed by pruning. A deleted
vertex is charged against a loss in its row or against its neighbours in R.
-/

section

open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] {w C ε d b E : ℝ} {T G G' : α → α → ℝ}
  {R R' : Finset α}

/-- Every removed vertex had a sufficient deficit when it was removed.
This invariant is monotone as further edges and vertices are removed. -/
def Charged (w d : ℝ) (T G : α → α → ℝ) (R : Finset α) : Prop :=
  ∀ x ∈ R, d / 2 ≤ deg w T x R + (deg w T x univ - deg w G x univ)

theorem Charged.mono (hc : Charged w d T G R) (hw : 0 ≤ w)
    (hgg : ∀ x y, G' x y ≤ G x y) : Charged w d T G' R := by
  intro x hx
  have hh : deg w G' x univ ≤ deg w G x univ := avg_le hw fun y _ => hgg x y
  linarith [hc x hx]

theorem Charged.prefix (hc : Charged w d T G R) (ht : Bounds w T)
    (hcomp : Majorant w C ε T) (hle : ∀ x y, G x y ≤ T x y)
    (he : edges w T univ univ - edges w G univ univ ≤ E) :
    d / 2 * mass w R ≤ E + C * mass w R ^ 2 + ε * mass w R := by
  have h₁ := avg_le ht.hw (s := R) (f := fun _ => d / 2)
    (g := fun x => deg w T x R + (deg w T x univ - deg w G x univ)) hc
  rw [avg_const, avg_add, avg_sub] at h₁
  have h₂ : edges w T R univ - edges w G R univ ≤ E := by
    refine le_trans ?_ he
    unfold edges
    rw [← avg_sub, ← avg_sub]
    exact avg_mono ht.hw (subset_univ R) fun x _ =>
      sub_nonneg.mpr (show deg w G x univ ≤ deg w T x univ from avg_le ht.hw fun y _ => hle x y)
  have h₃ := hcomp.square ht.hw R
  unfold edges at h₂ h₃
  linarith

/-- Inequalities guaranteeing that a single vertex cannot cross the
excluded interval of the pruning estimate. E is a cumulative budget. -/
structure Budget (w C ε d b E : ℝ) : Prop where
  dpos : 0 < d
  bpos : 0 ≤ b
  atom : w ≤ b
  width : 8 * C * b ≤ d
  noise : 8 * ε ≤ d
  cap : 8 * E ≤ d * b

theorem Budget.tight {E' : ℝ} (h : Budget w C ε d b E) (he : E' ≤ E) :
    Budget w C ε d b E' := { h with cap := by linarith [h.cap] }

theorem Budget.small (h : Budget w C ε d b E) (hC : 1 ≤ C) : 8 * b ≤ d := by
  linarith [h.width, mul_le_mul_of_nonneg_right hC h.bpos]

theorem Charged.small (hc : Charged w d T G R) (ht : Bounds w T)
    (hcomp : Majorant w C ε T) (hle : ∀ x y, G x y ≤ T x y)
    (he : edges w T univ univ - edges w G univ univ ≤ E)
    (hb : Budget w C ε d b E) (hR : mass w R ≤ 2 * b) :
    d * mass w R ≤ 8 * E ∧ mass w R ≤ b := by
  have h₁ := hc.prefix ht hcomp hle he
  have h₂ : 4 * C * mass w R ≤ d := by
    linarith [mul_le_mul_of_nonneg_left hR hcomp.nonneg, hb.width]
  have hm := mass_nonneg ht.hw R
  have h₃ : d * mass w R ≤ 8 * E := by
    linarith [mul_le_mul_of_nonneg_right h₂ hm, mul_le_mul_of_nonneg_right hb.noise hm]
  exact ⟨h₃, le_of_mul_le_mul_left (h₃.trans hb.cap) hb.dpos⟩

/-- Grow the charged set as far as possible within budget. At the remaining
vertices the loss in the entire row, including pruning, is at most d/2. -/
theorem Charged.close (hc : Charged w d T G R) (ht : Bounds w T)
    (hcomp : Majorant w C ε T) (hle : ∀ x y, G x y ≤ T x y)
    (he : edges w T univ univ - edges w G univ univ ≤ E)
    (hb : Budget w C ε d b E) (hR : mass w R ≤ b) :
    ∃ S : Finset α, R ⊆ S ∧ Charged w d T G S ∧ mass w S ≤ b ∧ d * mass w S ≤ 8 * E ∧
      ∀ x ∉ S, deg w T x S + (deg w T x univ - deg w G x univ) ≤ d / 2 := by
  classical
  let candidates := (univ : Finset α).powerset.filter
    fun S => R ⊆ S ∧ Charged w d T G S ∧ mass w S ≤ b
  have hr : R ∈ candidates :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ R), Subset.refl _, hc, hR⟩
  obtain ⟨S, hS, hmax⟩ := candidates.exists_max_image card ⟨R, hr⟩
  obtain ⟨hrs, hcs, hs⟩ := (mem_filter.mp hS).2
  have hsmall := (hcs.small ht hcomp hle he hb (by linarith [hb.bpos])).1
  refine ⟨S, hrs, hcs, hs, hsmall, ?_⟩
  intro x hx
  by_contra! hf
  have hnew : Charged w d T G (insert x S) := by
    intro y hy
    have hy' : d / 2 ≤ deg w T y S + (deg w T y univ - deg w G y univ) := by
      rcases mem_insert.mp hy with hxy | hy'
      · exact hxy.symm ▸ hf.le
      · exact hcs y hy'
    exact hy'.trans (add_le_add (ht.deg_mono y (subset_insert _ _)) le_rfl)
  have hnext : mass w (insert x S) ≤ 2 * b := by
    rw [mass_insert hx]; linarith [hb.atom]
  have hcap := (hnew.small ht hcomp hle he hb hnext).2
  have hyes : insert x S ∈ candidates :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hrs.trans (subset_insert _ _), hnew, hcap⟩
  have hbad := hmax _ hyes
  rw [card_insert_of_notMem hx] at hbad
  exact (Nat.not_succ_le_self _) hbad

variable [DecidableEq α]

/-- Part of the graph left after deleting the vertices in `R`. -/
def survivors (G : α → α → ℝ) (R : Finset α) := cut G (univ \ R)

theorem Bounds.survivors (h : Bounds w G) (R : Finset α) :
    Bounds w (survivors G R) := h.cut _

theorem survivor_edges_loss (hg : Bounds w G) (R : Finset α) :
    edges w G univ univ - edges w (survivors G R) univ univ ≤ 2 * mass w R := by
  unfold survivors
  rw [edges_cut_univ]
  have he (s : Finset α) :
      edges w G (univ \ R) s + edges w G R s = edges w G univ s :=
    avg_sdiff (subset_univ R) w (fun x => deg w G x s)
  linarith [he univ, he (univ \ R), edges_swap hg.symm w (univ \ R) univ,
    hg.edges_mass R univ, hg.edges_mass R (univ \ R)]

theorem survivor_degree (ht : Bounds w T) (hg : Bounds w G)
    (hle : ∀ x y, G x y ≤ T x y) {x : α} (hx : x ∉ R)
    (hc : deg w T x R + (deg w T x univ - deg w G x univ) ≤ d / 2)
    (s : Finset α) : deg w T x s - deg w (survivors G R) x s ≤ d / 2 := by
  have hle' : ∀ x y, survivors G R x y ≤ T x y :=
    fun a b => (cut_le hg _ a b).trans (hle _ _)
  refine (deg_loss ht.hw hle' x s).trans ?_
  rw [survivors, deg_cut_univ (mem_sdiff.mpr ⟨mem_univ x, hx⟩)]
  have hh : deg w G x (univ \ R) + deg w G x R = deg w G x univ :=
    avg_sdiff (subset_univ R) w (G x)
  have hR : deg w G x R ≤ deg w T x R := avg_le ht.hw fun y _ => hle x y
  linarith

theorem deg_survivors_sdiff {x : α} (G : α → α → ℝ) (R s : Finset α) :
    deg w (survivors G R) x (s \ R) = deg w (survivors G R) x s := by
  unfold deg avg
  congr 1
  apply sum_subset sdiff_subset
  intro y hy hy'
  have hR : y ∈ R := Classical.byContradiction fun hn => hy' (mem_sdiff.mpr ⟨hy, hn⟩)
  simp [survivors, cut, hR]

end Chowla.Paths

end

/-! ## Adaptive deletions with a cumulative budget

A state exposes the current surviving kernel G. The auxiliary kernel H
records only deletions made externally. It is a witness to the invariant,
so a new deletion may be chosen using only the actual remaining graph.
-/

section

open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] [DecidableEq α]
  {w C ε d b E e : ℝ} {T G H U : α → α → ℝ} {R S : Finset α}

/-- Record the external deletion from G to U in H, leaving the previously
pruned rows and columns unchanged. -/
def recordLoss (H G U : α → α → ℝ) (x y : α) := H x y - (G x y - U x y)

omit [Fintype α] [DecidableEq α] in
theorem recordLoss_le (h : ∀ x y, U x y ≤ G x y) (H : α → α → ℝ) (x y : α) :
    recordLoss H G U x y ≤ H x y := sub_le_self _ (sub_nonneg.mpr (h x y))

omit [DecidableEq α] in
theorem recordLoss_bound (hh : Bounds w H) (hg : Bounds w G) (hu : Bounds w U)
    (hgh : ∀ x y, G x y ≤ H x y) (hug : ∀ x y, U x y ≤ G x y) :
    Bounds w (recordLoss H G U) where
  hw := hh.hw
  nonneg x y := sub_nonneg.mpr ((sub_le_self _ (hu.nonneg _ _)).trans (hgh _ _))
  symm x y := by rw [recordLoss, recordLoss, hh.symm x y, hg.symm x y, hu.symm x y]
  row x := (avg_le hh.hw (fun y _ => recordLoss_le hug H x y)).trans (hh.row x)

omit [DecidableEq α] in
theorem recordLoss_mass (w : ℝ) (H G U : α → α → ℝ) :
    edges w (recordLoss H G U) univ univ =
      edges w H univ univ - (edges w G univ univ - edges w U univ univ) := by
  unfold edges deg recordLoss
  simp only [avg_sub]

theorem recordLoss_survivors (hrs : R ⊆ S) (H U : α → α → ℝ) :
    survivors (recordLoss H (survivors H R) U) S = survivors U S := by
  funext x y
  unfold recordLoss survivors cut
  split
  · rename_i hs
    have hxr := mem_sdiff.mpr ⟨mem_univ x, fun hx => (mem_sdiff.mp hs.1).2 (hrs hx)⟩
    have hyr := mem_sdiff.mpr ⟨mem_univ y, fun hy => (mem_sdiff.mp hs.2).2 (hrs hy)⟩
    simp only [ite_eq_left (And.intro hxr hyr)]; ring
  · rfl

/-- A stable graph after at most E total mass of external edge deletions. -/
structure State (w d b E : ℝ) (T G : α → α → ℝ) (R : Finset α) : Prop where
  small : mass w R ≤ b
  sharp : d * mass w R ≤ 8 * E
  witness : ∃ H, Bounds w H ∧ (∀ x y, H x y ≤ T x y) ∧
    edges w T univ univ - edges w H univ univ ≤ E ∧ Charged w d T H R ∧
    (∀ x ∉ R, deg w T x R + (deg w T x univ - deg w H x univ) ≤ d / 2) ∧
    G = survivors H R

theorem State.initial (ht : Bounds w T) (hd : 0 ≤ d) (hb : 0 ≤ b) :
    State w d b 0 T T ∅ := by
  refine ⟨by simpa [mass] using hb, by simp [mass], T, ht, fun _ _ => le_rfl, by simp, ?_, ?_, ?_⟩
  · intro x hx
    simp at hx
  · intro x _
    simp [deg]; linarith
  · funext x y
    simp [survivors, cut]

theorem State.bounds (st : State w d b E T G R) : Bounds w G := by
  obtain ⟨H, hh, _, _, _, _, rfl⟩ := st.witness
  exact hh.survivors R

theorem State.le (st : State w d b E T G R) (x y : α) : G x y ≤ T x y := by
  obtain ⟨H, hh, hle, _, _, _, rfl⟩ := st.witness
  exact (cut_le hh _ x y).trans (hle x y)

theorem State.loss (st : State w d b E T G R) :
    edges w T univ univ - edges w G univ univ ≤ E + 2 * mass w R := by
  obtain ⟨H, hh, _, he, _, _, rfl⟩ := st.witness
  linarith [survivor_edges_loss hh R]

theorem State.degree (st : State w d b E T G R) (ht : Bounds w T)
    {x : α} (hx : x ∉ R) (s : Finset α) :
    deg w T x s - d / 2 ≤ deg w G x (s \ R) := by
  obtain ⟨H, hh, hle, _, _, hc, rfl⟩ := st.witness
  rw [deg_survivors_sdiff]
  linarith [survivor_degree ht hh hle hx (hc x hx) s]

theorem State.paths (st : State w d b E T G R) (ht : Bounds w T)
    {A : Finset α} {σ β β' : ℝ} (hp : PathBound w T A σ β)
    (hb : β' + 4 * (E + 2 * b) ≤ β) :
    PathBound w G (A \ R) σ β' :=
  hp.thin ht st.bounds st.le sdiff_subset (by linarith [st.loss, st.small])

/-- One arbitrary external deletion followed by pruning. The estimate is
charged against the fixed initial kernel at the new cumulative budget E+e. -/
theorem State.update (st : State w d b E T G R) (ht : Bounds w T)
    (hcomp : Majorant w C ε T) (hu : Bounds w U) (hug : ∀ x y, U x y ≤ G x y)
    (he : edges w G univ univ - edges w U univ univ ≤ e)
    (hb : Budget w C ε d b (E + e)) :
    ∃ S : Finset α, R ⊆ S ∧ State w d b (E + e) T (survivors U S) S := by
  obtain ⟨H, hh, hle, hmass, hc, _, hg⟩ := st.witness
  have hgh : ∀ x y, G x y ≤ H x y := by
    rw [hg]
    exact cut_le hh _
  let H' := recordLoss H G U
  have hh' : Bounds w H' := recordLoss_bound hh st.bounds hu hgh hug
  have hle' : ∀ x y, H' x y ≤ T x y :=
    fun x y => (recordLoss_le hug H x y).trans (hle x y)
  have hmass' : edges w T univ univ - edges w H' univ univ ≤ E + e := by
    unfold H'
    rw [recordLoss_mass]
    linarith
  have hc' : Charged w d T H' R := hc.mono ht.hw (recordLoss_le hug H)
  obtain ⟨S, hrs, hcs, hs, hsharp, hd⟩ := hc'.close ht hcomp hle' hmass' hb st.small
  refine ⟨S, hrs, hs, hsharp, H', hh', hle', hmass', hcs, hd, ?_⟩
  unfold H'
  rw [hg, recordLoss_survivors hrs]

end Chowla.Paths

end

open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] [DecidableEq α]
  {w C ε t d b E σ β : ℝ} {T G : α → α → ℝ}
  {U W R : Finset α} {V : ℕ → Finset α}

/-- An interface for the next lift. V 0 is the union of two designated sets,
one of which has many length-four paths. New vertices in each of the next
four layers have substantial degree into the preceding layer. -/
structure Design (w : ℝ) (T : α → α → ℝ) (U W : Finset α) (V : ℕ → Finset α)
    (t d σ β : ℝ) : Prop where
  bounds : Bounds w T
  dpos : 0 < d
  small : d ≤ t
  start : V 0 = U ∪ W
  nested : Monotone V
  support : ∀ x y, 0 < T x y → x ∈ V 4 ∧ y ∈ V 4
  left : t ≤ mass w U
  right : t ≤ mass w W
  toRight : ∀ x ∈ U, t ≤ deg w T x W
  toLeft : ∀ x ∈ W, t ≤ deg w T x U
  new : ∀ i < 4, ∀ x ∈ (V (i + 1) \ V i), d ≤ deg w T x (V i)
  paths : PathBound w T U σ β

theorem Design.minimum (h : Design w T U W V t d σ β) {x : α} (hx : x ∈ V 4) :
    d ≤ deg w T x (V 4) := by
  have hdeg (i : ℕ) (hi : i ≤ 4) (hy : x ∈ V i) : d ≤ deg w T x (V 4) := by
    induction i with
    | zero =>
      rw [h.start] at hy
      have hsub : U ∪ W ⊆ V 4 := by rw [← h.start]; exact h.nested (Nat.zero_le _)
      rcases mem_union.mp hy with hu | hw
      · exact h.small.trans ((h.toRight x hu).trans
          (h.bounds.deg_mono x (subset_union_right.trans hsub)))
      · exact h.small.trans ((h.toLeft x hw).trans
          (h.bounds.deg_mono x (subset_union_left.trans hsub)))
    | succ i ih =>
      by_cases hprev : x ∈ V i
      · exact ih (Nat.le_of_succ_le hi) hprev
      · exact (h.new i hi x (mem_sdiff.mpr ⟨hy, hprev⟩)).trans
          (h.bounds.deg_mono x (h.nested (Nat.le_of_succ_le hi)))
  exact hdeg 4 le_rfl hx

theorem Design.edge_mass (h : Design w T U W V t d σ β) :
    t ^ 2 ≤ edges w T univ univ := by
  have hm := min_degree_mass h.bounds h.toRight
  rw [sq]
  exact ((mul_le_mul_of_nonneg_left h.left (h.dpos.le.trans h.small)).trans hm).trans
    (h.bounds.edges_mono (subset_univ _) (subset_univ _))

/-- Take the induced graph on the fourth layer. -/
theorem build_design (ht : Bounds w T) (hm : mass w (univ : Finset α) ≤ 2)
    (hd : 0 < d) (hdt : d ≤ t) (hdb : 32 * d ≤ β)
    (hu : t ≤ mass w U) (hw : t ≤ mass w W)
    (hud : ∀ x ∈ U, t ≤ deg w T x W) (hwd : ∀ x ∈ W, t ≤ deg w T x U)
    (hp : PathBound w T U σ β) :
    Design w (cut T (layer w T d (U ∪ W) 4)) U W (layer w T d (U ∪ W))
      t d σ (3 * β / 4) := by
  let L := layer w T d (U ∪ W)
  have hL : Monotone L := layer_mono _ _ _ _
  have hU : U ⊆ L 4 := subset_union_left.trans (layer_init _ _ _ _ _)
  have hW : W ⊆ L 4 := subset_union_right.trans (layer_init _ _ _ _ _)
  refine ⟨ht.cut _, hd, hdt, rfl, hL, ?_, hu, hw, ?_, ?_, ?_,
    hp.layers ht hm hd.le hdb subset_union_left⟩
  · intro x y hxy
    unfold cut at hxy
    split at hxy
    · assumption
    · exact False.elim ((lt_irrefl _) hxy)
  · intro x hx
    rw [deg_cut (hU hx) hW]; exact hud x hx
  · intro x hx
    rw [deg_cut (hW hx) hU]; exact hwd x hx
  · intro i hi x hx
    have hx' : x ∈ L 4 := hL hi (mem_sdiff.mp hx).1
    rw [deg_cut hx' (hL (Nat.le_of_succ_le hi))]
    exact layer_new hx

omit [Fintype α] in
theorem mass_removed (w : ℝ) (hw : 0 ≤ w) (U R : Finset α) :
    mass w U - mass w R ≤ mass w (U \ R) := by
  have hs := mass_sdiff (inter_subset_left (s₁ := U) (s₂ := R)) w
  have hi : U \ (U ∩ R) = U \ R := by
    ext x
    simp only [mem_sdiff, mem_inter]
    constructor
    · exact fun h => ⟨h.1, fun hy => h.2 ⟨h.1, hy⟩⟩
    · exact fun h => ⟨h.1, fun hy => h.2 hy.2⟩
  rw [hi] at hs
  linarith [mass_mono hw (show U ∩ R ⊆ R from inter_subset_right)]

theorem State.supp (h : State w d b E T G R) {x y : α} (hp : 0 < G x y) :
    x ∉ R ∧ y ∉ R := by
  obtain ⟨H, _, _, _, _, _, hg⟩ := h.witness
  rw [hg, survivors, cut] at hp
  split at hp
  · rename_i he
    exact ⟨(mem_sdiff.mp he.1).2, (mem_sdiff.mp he.2).2⟩
  · exact False.elim ((lt_irrefl _) hp)

/-- All original designated degree conditions persist on the surviving sets.
There is just one path-loss estimate against the original graph. -/
theorem Design.survive (h : Design w T U W V t d σ (3 * β / 4)) (st : State w d b E T G R)
    (hb : 2 * b ≤ t) (he : 16 * (E + 2 * b) ≤ β) :
    Design w G (U \ R) (W \ R) (fun i => V i \ R) (t / 2) (d / 2) σ (β / 2) := by
  refine ⟨st.bounds, by linarith [h.dpos], by linarith [h.small], ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, st.paths h.bounds h.paths (by linarith)⟩
  · rw [h.start, union_sdiff_distrib]
  · intro i j hij x hx
    exact mem_sdiff.mpr ⟨h.nested hij (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  · intro x y hxy
    have hs := h.support x y (hxy.trans_le (st.le x y))
    have hr := st.supp hxy
    exact ⟨mem_sdiff.mpr ⟨hs.1, hr.1⟩, mem_sdiff.mpr ⟨hs.2, hr.2⟩⟩
  · linarith [mass_removed w h.bounds.hw U R, h.left, st.small]
  · linarith [mass_removed w h.bounds.hw W R, h.right, st.small]
  · intro x hx
    obtain ⟨hU, hx'⟩ := mem_sdiff.mp hx
    linarith [h.toRight x hU, st.degree h.bounds hx' W, h.small]
  · intro x hx
    obtain ⟨hW, hx'⟩ := mem_sdiff.mp hx
    linarith [h.toLeft x hW, st.degree h.bounds hx' U, h.small]
  · intro i hi x hx
    obtain ⟨hmem, hn⟩ := mem_sdiff.mp hx
    obtain ⟨hV, hx'⟩ := mem_sdiff.mp hmem
    have hnn : x ∉ V i := fun hx'' => hn (mem_sdiff.mpr ⟨hx'', hx'⟩)
    linarith [h.new i hi x (mem_sdiff.mpr ⟨hV, hnn⟩), st.degree h.bounds hx' (V i)]

end Chowla.Paths

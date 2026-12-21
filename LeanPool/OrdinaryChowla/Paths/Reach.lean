/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paths.Kernel

/-! # From a dense relation to four-step paths

A rectangular lower bound for the two-step kernel suffices.
All losses and the dependence on the size of the two test subsets are explicit.
-/

@[expose] public section
noncomputable section

/-! ## Choosing a column with few bad pairs

These arguments work for an arbitrary relation on a finite weighted vertex set.
The two-step kernel counts common neighbours without requiring distinct vertices.
-/

section

open Finset
namespace Chowla.Paths

variable {α : Type*} {w : ℝ} {D : α → α → ℝ}
  {A s t : Finset α}

/-- A zero-one relation, vanishing outside the specified set of rows. -/
structure Relation (D : α → α → ℝ) (A : Finset α) : Prop where
  symm : ∀ x y, D x y = D y x
  bits : ∀ x y, D x y = 0 ∨ D x y = 1
  support : ∀ x y, D x y = 1 → x ∈ A

theorem Relation.nonneg (hd : Relation D A) (x y : α) : 0 ≤ D x y := by
  rcases hd.bits x y with h | h <;> simp [h]

theorem Relation.le (hd : Relation D A) (x y : α) : D x y ≤ 1 := by
  rcases hd.bits x y with h | h <;> simp [h]

theorem Relation.deg_nn (hd : Relation D A) (hw : 0 ≤ w) (x : α) (s : Finset α) :
    0 ≤ deg w D x s := avg_nonneg hw fun y _ => hd.nonneg x y

theorem Relation.deg_mass (hd : Relation D A) (hw : 0 ≤ w) (x : α) (s : Finset α) :
    deg w D x s ≤ mass w s := avg_le_mass hw fun y _ => hd.le x y

variable [Fintype α]

/-- Vertices whose entry in column `z` is one. -/
def col (D : α → α → ℝ) (z : α) : Finset α := univ.filter fun x => D x z = 1

theorem col_subset (hd : Relation D A) (z : α) : col D z ⊆ A := by
  intro x hx
  exact hd.support x z (mem_filter.mp hx).2

theorem avg_col (hd : Relation D A) (w : ℝ) (z : α) (f : α → ℝ) :
    avg w (col D z) f = avg w univ (fun x => D x z * f x) := by
  unfold col avg
  rw [sum_filter]
  congr 1
  exact sum_congr rfl fun x _ => by rcases hd.bits x z with h|h <;> simp [h]

theorem col_mass (hd : Relation D A) (w : ℝ) (z : α) :
    mass w (col D z) = deg w D z univ := by
  have h := avg_col hd w z (fun _ => 1)
  simp only [avg_const, mul_one] at h
  exact h.trans (avg_congr fun x _ => hd.symm x z)

/-- Mark pairs with common-neighbour mass below the given threshold. -/
def bad (w : ℝ) (D : α → α → ℝ) (v : ℝ) (x y : α) : ℝ :=
  if two w D x y < v then 1 else 0

theorem bad_nn (w : ℝ) (D : α → α → ℝ) (v : ℝ) (x y : α) :
    0 ≤ bad w D v x y := by
  unfold bad; split <;> simp

theorem bad_mass_le (hw : 0 ≤ w) (v : ℝ) {s' t' : Finset α}
    (hs : s ⊆ s') (ht : t ⊆ t') :
    edges w (bad w D v) s t ≤ edges w (bad w D v) s' t' :=
  (avg_le hw (fun x _ => avg_mono hw ht fun y _ => bad_nn w D v x y)).trans
    (avg_mono hw hs fun x _ => avg_nonneg hw fun y _ => bad_nn w D v x y)

theorem col_pairs (hd : Relation D A) (B : α → α → ℝ) (w : ℝ) :
    avg w univ (fun z => edges w B (col D z) (col D z)) =
      avg w univ (fun x => avg w univ (fun y => two w D x y * B x y)) := by
  have h (z : α) : edges w B (col D z) (col D z) =
      avg w univ (fun x => avg w univ (fun y => D x z * D y z * B x y)) := by
    rw [edges, avg_col hd]
    apply avg_congr
    intro x _
    rw [deg, avg_col hd, ← mul_avg]
    exact avg_congr fun _ _ => (mul_assoc _ _ _).symm
  simp_rw [h]
  rw [avg_comm w univ univ (fun z x => avg w univ (fun y => D x z * D y z * B x y))]
  apply avg_congr
  intro x _
  rw [avg_comm w univ univ (fun z y => D x z * D y z * B x y)]
  exact avg_congr fun y _ => avg_mul _ _ _ _

theorem bad_pairs_mean (hd : Relation D A) (hw : 0 ≤ w) {v : ℝ} (hv : 0 ≤ v) :
    avg w univ (fun z => edges w (bad w D v) (col D z) (col D z)) ≤
      mass w (univ : Finset α) * (mass w (univ : Finset α) * v) := by
  rw [col_pairs hd]
  have hf (x y : α) : two w D x y * bad w D v x y ≤ v := by
    unfold bad
    split
    · rename_i hx
      simpa using hx.le
    · simpa using hv
  conv_rhs =>
    rw [← avg_const w (univ : Finset α) v,
        ← avg_const w (univ : Finset α) (avg w univ (fun _ : α => v))]
  exact avg_le hw fun x _ => avg_le hw fun y _ => hf x y

/-- A deterministic averaging version of the random-column choice. -/
theorem choose_col (hd : Relation D A) (hw : 0 ≤ w)
    (hm : mass w (univ : Finset α) ≤ 2)
    {κ σ v : ℝ} (hk : 0 < κ) (hs : 0 < σ) (hv : 0 ≤ v)
    (hvs : 100 * v ≤ κ * σ ^ 2) (hdense : 4 * κ ≤ edges w D univ univ) :
    ∃ U ⊆ A, κ ≤ mass w U ∧ edges w (bad w D v) U U ≤ σ ^ 2 / 2 := by
  by_contra! h
  have hi (z : α) :
      mass w (col D z) * σ ^ 2 ≤ κ * σ ^ 2 +
        4 * edges w (bad w D v) (col D z) (col D z) := by
    by_cases hu : κ ≤ mass w (col D z)
    · have hh := h _ (col_subset hd z) hu
      have h2 := (mass_mono hw (subset_univ (col D z))).trans hm
      linarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg σ), mul_pos hk (sq_pos_of_pos hs)]
    · have hh : 0 ≤ edges w (bad w D v) (col D z) (col D z) :=
        avg_nonneg hw fun x _ => avg_nonneg hw fun y _ => bad_nn w D v x y
      linarith [mul_le_mul_of_nonneg_right (not_le.mp hu).le (sq_nonneg σ)]
  have hi' := avg_le (s := univ) (f := fun z => mass w (col D z) * σ ^ 2)
    (g := fun z => κ * σ ^ 2 + 4 * edges w (bad w D v) (col D z) (col D z))
    hw (fun z _ => hi z)
  simp_rw [col_mass hd, avg_mul, avg_add, avg_const, mul_avg] at hi'
  have hbad := bad_pairs_mean hd hw hv
  have hm0 := mass_nonneg hw (univ : Finset α)
  have hmm : mass w (univ : Finset α) * (mass w (univ : Finset α) * v) ≤ 2 * (2 * v) :=
    mul_le_mul hm (mul_le_mul_of_nonneg_right hm hv) (mul_nonneg hm0 hv) (by norm_num)
  unfold edges at hdense
  linarith [hbad.trans hmm, mul_le_mul_of_nonneg_right hdense (sq_nonneg σ),
    mul_le_mul_of_nonneg_right hm (mul_pos hk (sq_pos_of_pos hs)).le, mul_pos hk (sq_pos_of_pos hs)]

theorem common_mass (hd : Relation D A) (w : ℝ) (s t : Finset α) :
    edges w (two w D) s t =
      avg w univ (fun z => deg w D z s * deg w D z t) := by
  have eq (x : α) : deg w (two w D) x t =
      avg w univ (fun z => D x z * deg w D z t) := by
    unfold deg two
    rw [avg_comm w t univ (fun y z => D x z * D y z)]
    exact avg_congr fun z _ => (avg_congr fun y _ =>
      congrArg (D x z * ·) (hd.symm y z)).trans (mul_avg _ _ _ _)
  unfold edges
  simp_rw [eq]
  rw [avg_comm w s univ (fun x z => D x z * deg w D z t)]
  exact avg_congr fun z _ => (avg_congr fun x _ =>
    congrArg (· * deg w D z t) (hd.symm x z)).trans (avg_mul _ _ _ _)

theorem good_pairs (hd : Relation D A) (hw : 0 ≤ w) (v : ℝ)
    (s t : Finset α) :
    (mass w s * mass w t - edges w (bad w D v) s t) * v ≤ edges w (two w D) s t := by
  have hp (x y : α) : (1 - bad w D v x y) * v ≤ two w D x y := by
    unfold bad
    split
    · have h : 0 ≤ two w D x y :=
        avg_nonneg hw fun z _ => mul_nonneg (hd.nonneg x z) (hd.nonneg y z)
      simpa using h
    · rename_i h
      simpa using le_of_not_gt h
  have h := avg_le (s := s)
    (f := fun x => avg w t (fun y => (1 - bad w D v x y) * v))
    (g := fun x => deg w (two w D) x t) hw fun x _ => avg_le hw (fun y _ => hp x y)
  simp only [avg_mul, avg_sub, avg_const, mul_one] at h
  exact h

end Chowla.Paths

end

/-! ## Stability of the four-step mass under edge deletion -/

section

open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] {w : ℝ} {T T' : α → α → ℝ}
  {s t : Finset α}

theorem two_le (h : Bounds w T) (h' : Bounds w T') (hle : ∀ x y, T' x y ≤ T x y) (x y : α) :
    two w T' x y ≤ two w T x y :=
  avg_le h.hw fun z _ => mul_le_mul (hle x z) (hle y z) (h'.nonneg y z) (h.nonneg x z)

theorem deg_loss (hw : 0 ≤ w) (hle : ∀ x y, T' x y ≤ T x y)
    (x : α) (s : Finset α) :
    deg w T x s - deg w T' x s ≤ deg w T x univ - deg w T' x univ := by
  unfold deg
  rw [← avg_sub, ← avg_sub]
  exact avg_mono hw (subset_univ s) fun y _ => sub_nonneg.mpr (hle x y)

theorem edges_two (h : Bounds w T) :
    edges w (two w T) univ univ =
      avg w univ (fun x => deg w T x univ * deg w T x univ) := by
  unfold edges
  simp_rw [deg_two h]
  exact step_sum h (fun x => deg w T x univ)

private theorem prod_loss {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b' ≤ b) (ha1 : a' ≤ 1)
    (hb1 : b ≤ 1) : a * b - a' * b' ≤ (a - a') + (b - b') := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb1),
    mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ha1)]

theorem edges_two_loss (h : Bounds w T) (h' : Bounds w T') (hle : ∀ x y, T' x y ≤ T x y) :
    edges w (two w T) univ univ - edges w (two w T') univ univ ≤
      2 * (edges w T univ univ - edges w T' univ univ) := by
  rw [edges_two h, edges_two h']
  unfold edges
  rw [← avg_sub, ← avg_sub, two_mul, ← avg_add]
  apply avg_le h.hw
  intro x _
  have hd : deg w T' x univ ≤ deg w T x univ := avg_le h.hw fun y _ => hle x y
  exact prod_loss hd hd (h'.row x) (h.row x)

/-- Removing a directed mass of edges changes the four-step mass
between any two subsets by at most four times that mass. -/
theorem quad_loss (h : Bounds w T) (h' : Bounds w T') (hle : ∀ x y, T' x y ≤ T x y)
    (s t : Finset α) :
    quad w T s t - quad w T' s t ≤
      4 * (edges w T univ univ - edges w T' univ univ) := by
  have h2 := two_le h h' hle
  refine le_trans (b := 2 * (edges w (two w T) univ univ - edges w (two w T') univ univ)) ?_
    (by linarith [edges_two_loss h h' hle])
  unfold quad edges
  rw [← avg_sub, ← avg_sub, two_mul, ← avg_add]
  apply avg_le h.hw
  intro x _
  have hd (u : Finset α) : deg w (two w T') x u ≤ deg w (two w T) x u :=
    avg_le h.hw fun y _ => h2 x y
  exact (prod_loss (hd s) (hd t) (h'.two.deg_le x s) (h.two.deg_le x t)).trans
    (add_le_add (deg_loss h.hw h2 x s) (deg_loss h.hw h2 x t))

theorem pos_two (h : Bounds w T) {x y : α} (hp : 0 < two w T x y) :
    ∃ z, 0 < T x z ∧ 0 < T z y := by
  obtain ⟨z, _, hz⟩ := avg_exists_pos h.hw hp
  exact ⟨z, pos_of_mul_pos_left hz (h.nonneg y z), (h.symm y z) ▸
    pos_of_mul_pos_right hz (h.nonneg x z)⟩

/-- A positive four-step mass contains a walk, allowing repeated vertices. -/
theorem exists_path (h : Bounds w T) (hp : 0 < quad w T s t) :
    ∃ a ∈ s, ∃ b c d e, e ∈ t ∧ 0 < T a b ∧ 0 < T b c ∧ 0 < T c d ∧ 0 < T d e := by
  obtain ⟨c, _, hc⟩ := avg_exists_pos h.hw hp
  obtain ⟨a, ha, hac⟩ := avg_exists_pos h.hw
    (pos_of_mul_pos_left hc (h.two.deg_nn c t))
  obtain ⟨e, he, hce⟩ := avg_exists_pos h.hw
    (pos_of_mul_pos_right hc (h.two.deg_nn c s))
  rw [two_symm] at hac
  obtain ⟨b, hab, hbc⟩ := pos_two h hac
  obtain ⟨d, hcd, hde⟩ := pos_two h hce
  exact ⟨a, ha, b, c, d, e, he, hab, hbc, hcd, hde⟩

end Chowla.Paths

end

open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] {w : ℝ} {T D : α → α → ℝ}
  {A U S R : Finset α} {κ σ v h η β : ℝ}

/-- The lower bound holding simultaneously for all large subsets of U. -/
def PathBound (w : ℝ) (T : α → α → ℝ) (U : Finset α) (σ β : ℝ) : Prop :=
  ∀ S ⊆ U, ∀ R ⊆ U, σ ≤ mass w S → σ ≤ mass w R → β ≤ quad w T S R

/-- Atomwise lower bounds on T² are unnecessary. This uniform family of
cut inequalities is the only comparison used to choose the good set. -/
def Detects (w : ℝ) (T D : α → α → ℝ) (h η : ℝ) : Prop :=
  ∀ s t, h * edges w D s t ≤ edges w (two w T) s t + η

theorem common_cut (hd : Relation D A) (hw : 0 ≤ w)
    (hm : mass w (univ : Finset α) ≤ 2) (S R Z : Finset α) [DecidableEq α] :
    edges w (two w D) S R ≤ 2 * (edges w D Z S + edges w D (univ \ Z) R) := by
  rw [common_mass hd]
  let p := fun z => deg w D z S * deg w D z R
  rw [← avg_sdiff (subset_univ Z) w p, add_comm, mul_add]
  apply add_le_add
  · unfold edges
    rw [← mul_avg]
    apply avg_le hw
    intro z _
    exact (mul_le_mul_of_nonneg_left
      ((hd.deg_mass hw z R).trans ((mass_mono hw (subset_univ R)).trans hm))
      (hd.deg_nn hw z S)).trans_eq (mul_comm _ _)
  · unfold edges
    rw [← mul_avg]
    apply avg_le hw
    intro z _
    exact mul_le_mul_of_nonneg_right
      ((hd.deg_mass hw z S).trans ((mass_mono hw (subset_univ S)).trans hm))
      (hd.deg_nn hw z R)

theorem small_bad_common (hd : Relation D A) (hw : 0 ≤ w) (hs : 0 < σ) (hv : 0 ≤ v)
    (hb : edges w (bad w D v) U U ≤ σ ^ 2 / 2) (hSU : S ⊆ U) (hRU : R ⊆ U)
    (hS : σ ≤ mass w S) (hR : σ ≤ mass w R) :
    v * σ ^ 2 / 2 ≤ edges w (two w D) S R := by
  have hst := mul_le_mul hS hR hs.le (mass_nonneg hw S)
  have hbad := (bad_mass_le (D := D) hw v hSU hRU).trans hb
  refine le_trans ?_ (good_pairs hd hw v S R)
  have h0 : σ ^ 2 / 2 ≤ mass w S * mass w R - edges w (bad w D v) S R := by
    linarith
  linarith [mul_le_mul_of_nonneg_right h0 hv]

theorem lower_min (hd : Relation D A) (hw : 0 ≤ w)
    (hm : mass w (univ : Finset α) ≤ 2) (ht : Detects w T D h η)
    (hh : 0 ≤ h) (he : 16 * η ≤ h * v * σ ^ 2)
    (hc : v * σ ^ 2 / 2 ≤ edges w (two w D) S R) :
    h * v * σ ^ 2 / 8 ≤ avg w univ (fun z =>
      min (deg w (two w T) z S) (deg w (two w T) z R)) := by
  classical
  let f := fun z => deg w (two w T) z S
  let g := fun z => deg w (two w T) z R
  let Z := univ.filter fun z => f z ≤ g z
  have hZ : avg w Z (fun z => min (f z) (g z)) = edges w (two w T) Z S :=
    avg_congr fun z hz => min_eq_left (mem_filter.mp hz).2
  have hY : avg w (univ \ Z) (fun z => min (f z) (g z)) =
      edges w (two w T) (univ \ Z) R := by
    apply avg_congr
    intro z hz
    have hn : ¬ f z ≤ g z := fun hle =>
      (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨mem_univ _, hle⟩)
    exact min_eq_right (le_of_not_ge hn)
  have hp := hc.trans (common_cut hd hw hm S R Z)
  change _ ≤ avg w univ (fun z => min (f z) (g z))
  rw [← avg_sdiff (subset_univ Z), hZ, hY]
  linarith [mul_le_mul_of_nonneg_left hp hh, ht Z S, ht (univ \ Z) R]

theorem quad_of_min (hw : Bounds w T) (hm : mass w (univ : Finset α) ≤ 2)
    {b : ℝ} (hb : 0 ≤ b) (hmin : b ≤ avg w univ (fun z =>
      min (deg w (two w T) z S) (deg w (two w T) z R))) :
    b ^ 2 / 2 ≤ quad w T S R := by
  let f := fun z => deg w (two w T) z S
  let g := fun z => deg w (two w T) z R
  have hle : avg w univ (fun z => min (f z) (g z) ^ 2) ≤ quad w T S R := by
    apply avg_le hw.hw
    intro z _
    have hnn : 0 ≤ min (f z) (g z) :=
      le_min (hw.two.deg_nn z S) (hw.two.deg_nn z R)
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hnn (hw.two.deg_nn z S)
  have h1 := pow_le_pow_left₀ hb hmin 2
  have h2 := h1.trans (avg_sq_le w univ (fun z => min (f z) (g z)))
  have h3 := mul_le_mul hm hle (avg_nonneg hw.hw fun _ _ => sq_nonneg _) (by norm_num)
  linarith [h2.trans h3]

/-- Dense bounded relation implies a uniform four-step lower bound on a large set.
The vertex subset can be chosen inside a prescribed set of high-degree vertices. -/
theorem four_step_of_detects (hw : Bounds w T)
    (hm : mass w (univ : Finset α) ≤ 2) (hd : Relation D A)
    (ht : Detects w T D h η) (hdense : 4 * κ ≤ edges w D univ univ)
    (hk : 0 < κ) (hs : 0 < σ) (hv : 0 ≤ v) (hh : 0 ≤ h)
    (hvs : 100 * v ≤ κ * σ ^ 2) (he : 16 * η ≤ h * v * σ ^ 2) :
    ∃ U ⊆ A, κ ≤ mass w U ∧ PathBound w T U σ ((h * v * σ ^ 2 / 8) ^ 2 / 2) := by
  obtain ⟨U, hU, hu, hb⟩ := choose_col hd hw.hw hm hk hs hv hvs hdense
  refine ⟨U, hU, hu, ?_⟩
  intro S hS R hR hsm hrm
  have hc := small_bad_common hd hw.hw hs hv hb hS hR hsm hrm
  exact quad_of_min hw hm (by positivity) (lower_min hd hw.hw hm ht hh he hc)

/-- The four-step property survives a further thinning of the edge kernel. -/
theorem PathBound.thin (hp : PathBound w T U σ β) {T' : α → α → ℝ}
    (hT : Bounds w T) (hT' : Bounds w T') (hle : ∀ x y, T' x y ≤ T x y)
    {U' : Finset α} (hu : U' ⊆ U)
    {β' : ℝ} (hb : β' + 4 * (edges w T univ univ - edges w T' univ univ) ≤ β) :
    PathBound w T' U' σ β' := by
  intro s hs t ht hs' ht'
  linarith [hp s (hs.trans hu) t (ht.trans hu) hs' ht', quad_loss hT hT' hle s t]

end Chowla.Paths

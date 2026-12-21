/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paths.Design
public import LeanPool.OrdinaryChowla.Paths.Reaches

/-! # Propagating the strong and weak walks

The first weak step uses the comparison from the original graph. The next
five use only the degree conditions and the unit column sum bound.
-/

@[expose] public section
noncomputable section

/-! ## A rectangular upper bound from the quadratic error estimate -/

section

open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] {w ε C : ℝ} {E T : α → α → ℝ}

theorem form_add (E : α → α → ℝ) (f g : α → ℝ) (w : ℝ) :
    form w E univ univ (fun x => f x + g x) (fun x => f x + g x) =
      form w E univ univ f f + form w E univ univ f g +
        (form w E univ univ g f + form w E univ univ g g) := by
  simp only [form, add_mul, mul_add, avg_add]
  ring

theorem form_diff (E : α → α → ℝ) (f g : α → ℝ) (w : ℝ) :
    form w E univ univ (fun x => f x - g x) (fun x => f x - g x) =
      form w E univ univ f f - form w E univ univ f g -
        (form w E univ univ g f - form w E univ univ g g) := by
  simp only [form, sub_mul, mul_sub, avg_sub]
  ring

theorem dot_parallelogram (f g : α → ℝ) (w : ℝ) :
    dot w univ (fun x => f x + g x) (fun x => f x + g x) +
      dot w univ (fun x => f x - g x) (fun x => f x - g x) =
      2 * (dot w univ f f + dot w univ g g) := by
  simp only [dot, add_mul, mul_add, sub_mul, mul_sub, avg_add, avg_sub]
  ring

/-- Polarization without a symmetry assumption on the error kernel. -/
theorem SmallForm.cross (he : SmallForm w ε E) (f g : α → ℝ) :
    form w E univ univ f g + form w E univ univ g f ≤
      ε * (dot w univ f f + dot w univ g g) := by
  have h1 := (abs_le.mp (he (fun x => f x + g x))).2
  have h2 := (abs_le.mp (he (fun x => f x - g x))).1
  rw [form_add] at h1
  rw [form_diff] at h2
  have h3 := congrArg (ε * ·) (dot_parallelogram f g w)
  linarith

theorem Majorant.rect (h : Majorant w C ε T) (ht : Bounds w T) (s t : Finset α) :
    edges w T s t ≤ C * mass w s * mass w t + ε * (mass w s + mass w t) / 2 := by
  classical
  obtain ⟨E, he, hs⟩ := h.error
  have hr := hs.cross (ind s) (ind t)
  rw [form_ind, form_ind, dot_ind, dot_ind] at hr
  have hb (a b : Finset α) :
      edges w T a b ≤ mass w a * (mass w b * C) + edges w E a b := by
    have hle : edges w T a b ≤ total w (fun x y => C + E x y) a b :=
      edges_le ht.hw fun _ _ _ _ => he _ _
    rw [total_add w a b (fun _ _ => C) E, total_const] at hle
    exact hle
  linarith [hb s t, hb t s, edges_swap ht.symm w s t]

end Chowla.Paths

end

/-! ## Counting vertices left outside the strong and weak walks -/

section

open Finset
namespace Chowla.Paths

variable {α : Type*}
  {S A B : Finset α} {Ts Tw T : α → α → ℝ} {n : ℕ} {x y : α}

/-- Four strong steps followed by at most n weak steps. -/
def Arrives (Ts Tw : α → α → ℝ) (S : Finset α) (n : ℕ) (x : α) : Prop :=
  ∃ y, Reaches Ts S 4 y ∧ Reaches Tw {y} n x

open scoped Classical in
/-- Vertices of `A` not reached within the specified number of steps. -/
def missing (Ts Tw : α → α → ℝ) (S : Finset α) (n : ℕ) (A : Finset α) : Finset α :=
  A.filter fun x => ¬ Arrives Ts Tw S n x

open scoped Classical in
theorem mem_missing :
    x ∈ missing Ts Tw S n A ↔ x ∈ A ∧ ¬ Arrives Ts Tw S n x := mem_filter

open scoped Classical in
theorem missing_subset (Ts Tw : α → α → ℝ) (S : Finset α) (n : ℕ) (A : Finset α) :
    missing Ts Tw S n A ⊆ A := filter_subset _ _

theorem Arrives.more (h : Arrives Ts Tw S n x) : Arrives Ts Tw S (n + 1) x := by
  obtain ⟨z, hz, hx⟩ := h
  exact ⟨z, hz, hx.more⟩

theorem Arrives.step (h : Arrives Ts Tw S n x) (he : 0 < Tw x y) :
    Arrives Ts Tw S (n + 1) y := by
  obtain ⟨z, hz, hx⟩ := h
  exact ⟨z, hz, hx.step he⟩

theorem Arrives.strong (Tw : α → α → ℝ) (h : Reaches Ts S 4 x) :
    Arrives Ts Tw S 0 x :=
  ⟨x, h, Reaches.start _ (mem_singleton_self _)⟩

variable [Fintype α] {w e t σ β : ℝ}

/-- The strong phase of propagation. -/
theorem missing_strong (h : Bounds w T) (hs : Bounds w Ts) (hle : ∀ x y, Ts x y ≤ T x y)
    (hp : PathBound w T A σ β)
    (hloss : edges w T univ univ - edges w Ts univ univ < β / 4)
    (hS : S ⊆ A) (hSm : σ ≤ mass w S) (Tw : α → α → ℝ) :
    mass w (missing Ts Tw S 0 A) < σ := by
  by_contra! hm
  let R := missing Ts Tw S 0 A
  have hq : 0 < quad w Ts S R := by
    linarith [hp S hS R (missing_subset _ _ _ _ _) hSm hm, quad_loss h hs hle S R]
  obtain ⟨a, ha, b, c, d, x, hx, hab, hbc, hcd, hdx⟩ := exists_path hs hq
  exact (mem_missing.mp hx).2
    (Arrives.strong Tw (((((Reaches.start Ts ha).step hab).step hbc).step hcd).step hdx))

theorem no_edges_arrived (hw : Bounds w Tw) (hx : x ∈ missing Ts Tw S (n + 1) B)
    (A : Finset α) : deg w Tw x A = deg w Tw x (missing Ts Tw S n A) := by
  classical
  unfold deg missing
  rw [avg_filter]
  apply avg_congr
  intro y _
  split
  · rfl
  · rename_i h
    have ha := Classical.byContradiction h
    refine le_antisymm (le_of_not_gt ?_) (hw.nonneg _ _)
    intro he
    exact (mem_missing.mp hx).2 (ha.step (he.trans_eq (hw.symm x y)))

/-- At the next step every unavailable edge either has already been
deleted, or points to a vertex missed at the previous step. -/
theorem missing_edges (h : Bounds w T) (hw : Bounds w Tw) (hle : ∀ x y, Tw x y ≤ T x y)
    (hloss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (hd : ∀ x ∈ B, t ≤ deg w T x A) (Ts : α → α → ℝ) (S : Finset α) (n : ℕ) :
    t * mass w (missing Ts Tw S (n + 1) B) ≤
      e + edges w T (missing Ts Tw S (n + 1) B) (missing Ts Tw S n A) := by
  let R := missing Ts Tw S (n + 1) B
  let P := missing Ts Tw S n A
  have h1 (x : α) (hx : x ∈ R) :
      t ≤ (deg w T x univ - deg w Tw x univ) + deg w T x P := by
    have hd' := hd x (mem_missing.mp hx).1
    have hh : deg w Tw x P ≤ deg w T x P := avg_le h.hw fun y _ => hle x y
    have he : deg w Tw x A = deg w Tw x P := no_edges_arrived hw hx A
    linarith [deg_loss h.hw hle x A]
  have h2 := avg_le h.hw (s := R) (f := fun _ => t)
    (g := fun x => (deg w T x univ - deg w Tw x univ) + deg w T x P) h1
  rw [avg_const, avg_add, mul_comm] at h2
  refine h2.trans (add_le_add ?_ le_rfl)
  refine le_trans (avg_mono h.hw (subset_univ R) (fun x _ =>
    sub_nonneg.mpr (show deg w Tw x univ ≤ deg w T x univ from avg_le h.hw fun y _ => hle x y))) ?_
  rw [avg_sub]
  exact hloss

variable [DecidableEq α]

theorem missing_new (h : Bounds w T) (hw : Bounds w Tw) (hle : ∀ x y, Tw x y ≤ T x y)
    (hloss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (hd : ∀ x ∈ B \ A, t ≤ deg w T x A) (Ts : α → α → ℝ) (S : Finset α) (n : ℕ) :
    t * mass w (missing Ts Tw S (n + 1) (B \ A)) ≤ e + mass w (missing Ts Tw S n A) := by
  refine (missing_edges h hw hle hloss hd Ts S n).trans (add_le_add le_rfl ?_)
  rw [edges_swap h.symm]
  exact h.edges_mass _ _

omit [Fintype α] in
theorem missing_union (hw : 0 ≤ w) (Ts Tw : α → α → ℝ) (S A B : Finset α) (n : ℕ) :
    mass w (missing Ts Tw S (n + 1) B) ≤
      mass w (missing Ts Tw S n A) + mass w (missing Ts Tw S (n + 1) (B \ A)) := by
  have hs : missing Ts Tw S (n + 1) B ⊆
      missing Ts Tw S n A ∪ missing Ts Tw S (n + 1) (B \ A) := by
    intro x hx
    obtain ⟨hb, hn⟩ := mem_missing.mp hx
    by_cases ha : x ∈ A
    · exact mem_union.mpr (.inl (mem_missing.mpr ⟨ha, fun h => hn h.more⟩))
    · exact mem_union.mpr (.inr (mem_missing.mpr ⟨mem_sdiff.mpr ⟨hb, ha⟩, hn⟩))
  refine (mass_mono hw hs).trans ?_
  unfold mass
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_union_le _ _) hw

theorem missing_step (h : Bounds w T) (hw : Bounds w Tw) (hle : ∀ x y, Tw x y ≤ T x y)
    (hloss : edges w T univ univ - edges w Tw univ univ ≤ e) (he : 0 ≤ e)
    (ht : 0 < t) (ht' : t ≤ 1) (hd : ∀ x ∈ B \ A, t ≤ deg w T x A)
    (Ts : α → α → ℝ) (S : Finset α) (n : ℕ) :
    e + mass w (missing Ts Tw S (n + 1) B) ≤ (e + mass w (missing Ts Tw S n A)) * (2 / t) := by
  rw [← mul_div_assoc, le_div_iff₀ ht]
  have h1 := mul_le_mul_of_nonneg_left (missing_union h.hw Ts Tw S A B n) ht.le
  have h2 := mul_le_of_le_one_right (add_nonneg he
    (mass_nonneg h.hw (missing Ts Tw S n A))) ht'
  linarith [missing_new h hw hle hloss hd Ts S n]

end Chowla.Paths

end

open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] [DecidableEq α] {w C ε t d σ β e : ℝ}
  {T Ts Tw : α → α → ℝ} {U W S : Finset α} {V : ℕ → Finset α}

theorem Design.side_le_one (h : Design w T U W V t d σ β) : t ≤ 1 := by
  have hp : 0 < mass w U := (h.dpos.trans_le h.small).trans_le h.left
  have hu : U.Nonempty := by
    by_contra! hh
    simp [hh, mass] at hp
  obtain ⟨x, hx⟩ := hu
  exact (h.toRight x hx).trans (h.bounds.deg_le _ _)

theorem missing_first (h : Design w T U W V t d σ β) (hc : Majorant w C ε T)
    (hm : mass w (univ : Finset α) ≤ 2) (hw : Bounds w Tw)
    (hle : ∀ x y, Tw x y ≤ T x y)
    (hloss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (he : ε ≤ e) (hsig : C * σ ≤ t / 2) (hu : mass w (missing Ts Tw S 0 U) < σ) :
    e + mass w (missing Ts Tw S 1 W) ≤ 4 * e * (2 / t) := by
  let A := missing Ts Tw S 0 U
  let B := missing Ts Tw S 1 W
  have ht := h.dpos.trans_le h.small
  have ha : C * mass w A ≤ t / 2 :=
    (mul_le_mul_of_nonneg_left hu.le hc.nonneg).trans hsig
  have h₁ : t * mass w B ≤ e + edges w T B A :=
    missing_edges h.bounds hw hle hloss h.toLeft Ts S 0
  have h₂ := hc.rect h.bounds B A
  have h₃ : mass w B + mass w A ≤ 4 := by
    linarith [(mass_mono h.bounds.hw (subset_univ B)).trans hm,
      (mass_mono h.bounds.hw (subset_univ A)).trans hm]
  have h₄ := mul_le_mul_of_nonneg_right ha (mass_nonneg h.bounds.hw B)
  have h₅ := mul_le_mul_of_nonneg_left h₃ hc.eps
  have h₆ : t * mass w B ≤ 6 * e := by linarith
  rw [← mul_div_assoc, le_div_iff₀ ht]
  change (e + mass w B) * t ≤ _
  have he' := hc.eps.trans he
  linarith [mul_le_of_le_one_right he' h.side_le_one]

theorem missing_layers (h : Design w T U W V t d σ β)
    (hw : Bounds w Tw) (hle : ∀ x y, Tw x y ≤ T x y)
    (hloss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (he : 0 ≤ e) (hW : e + mass w (missing Ts Tw S 1 W) ≤ 4 * e * (2 / t))
    (i : ℕ) (hi : i ≤ 4) :
    e + mass w (missing Ts Tw S (2 + i) (V i)) ≤
      4 * e * (2 / t) ^ 2 * (2 / d) ^ i := by
  have ht := h.dpos.trans_le h.small
  induction i with
  | zero =>
    have h₀ : ∀ x ∈ V 0 \ W, t ≤ deg w T x W := by
      intro x hx
      rw [h.start] at hx
      obtain ⟨hmem, hn⟩ := mem_sdiff.mp hx
      exact h.toRight x ((mem_union.mp hmem).resolve_right hn)
    have h₁ := missing_step h.bounds hw hle hloss he ht h.side_le_one h₀ Ts S 1
    refine h₁.trans ?_
    rw [pow_zero, mul_one, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hW (by positivity)
  | succ i ih =>
    have h₁ := missing_step h.bounds hw hle hloss he h.dpos
      (h.small.trans h.side_le_one) (h.new i hi) Ts S (2 + i)
    refine h₁.trans ?_
    rw [pow_succ (2 / d), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hi))
      (div_nonneg (by norm_num) h.dpos.le)

/-- Quantitative exceptional mass with separate dependence on both the
bipartite degree threshold t and the new-layer threshold d. -/
theorem Design.spread_sharp (h : Design w T U W V t d σ β) (hc : Majorant w C ε T)
    (hm : mass w (univ : Finset α) ≤ 2) (hs : Bounds w Ts) (hw : Bounds w Tw)
    (h₁ : ∀ x y, Ts x y ≤ T x y) (h₂ : ∀ x y, Tw x y ≤ T x y)
    (hsLoss : edges w T univ univ - edges w Ts univ univ < β / 4)
    (hwLoss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (he : ε ≤ e) (hsig : C * σ ≤ t / 2) (hS : S ⊆ U) (hSm : σ ≤ mass w S) :
    ∃ R ⊆ V 4, mass w R ≤ 4 * e * (2 / t) ^ 2 * (2 / d) ^ 4 ∧
      ∀ x ∈ V 4 \ R, ∃ y, Reaches Ts S 4 y ∧ Reaches Tw {y} 6 x := by
  have hu := missing_strong h.bounds hs h₁ h.paths hsLoss hS hSm Tw
  have hW := missing_first h hc hm hw h₂ hwLoss he hsig hu
  have he' := hc.eps.trans he
  have hL := missing_layers h hw h₂ hwLoss he' hW 4 le_rfl
  refine ⟨missing Ts Tw S 6 (V 4), missing_subset _ _ _ _ _,
    (le_add_of_nonneg_left he').trans hL, ?_⟩
  intro x hx
  obtain ⟨hx', hn⟩ := mem_sdiff.mp hx
  exact Classical.byContradiction fun hne => hn (mem_missing.mpr ⟨hx', hne⟩)

/-- Four strong steps and six weak steps suffice at every surviving layer. -/
theorem Design.spread (h : Design w T U W V t d σ β) (hc : Majorant w C ε T)
    (hm : mass w (univ : Finset α) ≤ 2) (hs : Bounds w Ts) (hw : Bounds w Tw)
    (h₁ : ∀ x y, Ts x y ≤ T x y) (h₂ : ∀ x y, Tw x y ≤ T x y)
    (hsLoss : edges w T univ univ - edges w Ts univ univ < β / 4)
    (hwLoss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (he : ε ≤ e) (hsig : C * σ ≤ t / 2) (hS : S ⊆ U) (hSm : σ ≤ mass w S) :
    ∃ R ⊆ V 4, mass w R ≤ 10 * e * (2 / d) ^ 6 ∧
      ∀ x ∈ V 4 \ R, ∃ y, Reaches Ts S 4 y ∧ Reaches Tw {y} 6 x := by
  obtain ⟨R, hR, hmR, hr⟩ := h.spread_sharp hc hm hs hw h₁ h₂ hsLoss hwLoss he hsig hS hSm
  have he' := hc.eps.trans he
  have hd := h.dpos
  have ht := hd.trans_le h.small
  refine ⟨R, hR, hmR.trans ?_, hr⟩
  rw [show (6 : ℕ) = 2 + 4 from rfl, pow_add, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact mul_le_mul (by linarith)
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) hd h.small) _)
    (sq_nonneg _) (by positivity)

end Chowla.Paths

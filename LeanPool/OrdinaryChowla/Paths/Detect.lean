/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paths.Comparison
public import LeanPool.OrdinaryChowla.Paths.Reach

/-! # Detection of four-step paths by the normalized square of a truncated kernel -/

@[expose] public section
noncomputable section

/-! ## Spectral truncation of the edge kernel

The proof of the diagonal estimate pairs the row inequality directly with
the diagonal itself. This gives the stronger absorption condition using r⁴.
-/

section

open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] {w C ε r : ℝ} {T : α → α → ℝ}

theorem row_sq (h : Bounds w T) (f : α → ℝ) (x : α) :
    step w T f x ^ 2 ≤ step w T (fun y => f y ^ 2) x := by
  have hn (y : α) : 0 ≤ T x y * f y ^ 2 := mul_nonneg (h.nonneg _ _) (sq_nonneg _)
  have hc : step w T f x ^ 2 ≤ deg w T x univ * step w T (fun y => f y ^ 2) x :=
    avg_cauchy (fun _ _ => h.nonneg _ _) (fun _ _ => hn _) fun _ _ => by ring_nf; exact le_rfl
  exact hc.trans (mul_le_of_le_one_left (avg_nonneg h.hw fun _ _ => hn _) (h.row x))

namespace Frame
variable [DecidableEq α] (F : Frame w T)

/-- Spectral weights after retaining both signs of the large spectrum. -/
def keep (r : ℝ) (i : α) : ℝ := if r ≤ |F.val i| then F.val i else 0

/-- Squared spectral mass of the retained eigenvalues. -/
def energy (r : ℝ) : ℝ := ∑ i, F.keep r i ^ 2

/-- Diagonal mass determined by the retained spectrum. -/
def g (r : ℝ) := diagonalMass F.e (F.keep r)

theorem g_nn (r : ℝ) (x : α) : 0 ≤ F.g r x := diagonalMass_nonneg _ _ _

theorem energy_nn (r : ℝ) : 0 ≤ F.energy r := sum_nonneg fun _ _ => sq_nonneg _

theorem g_mean (r : ℝ) : avg w univ (F.g r) = ∑ i, |F.keep r i| := by
  unfold g diagonalMass
  simp only [avg_sum, mul_avg]
  apply sum_congr rfl
  intro i _
  have he := F.unit i
  rw [dot_sq] at he
  rw [he, mul_one]

theorem g_mean_le (r : ℝ) : r * avg w univ (F.g r) ≤ F.energy r := by
  rw [g_mean, mul_sum]
  apply sum_le_sum
  intro i _
  unfold keep
  split
  · rename_i hi
    have he := mul_le_mul_of_nonneg_right hi (abs_nonneg (F.val i))
    simpa only [← sq, sq_abs] using he
  · simp

theorem g_lower (h : Bounds w T) (hr : 0 ≤ r) (x : α) :
    r ^ 2 * F.g r x ≤ step w T (F.g r) x := by
  unfold g diagonalMass step
  simp only [mul_sum, avg_sum]
  apply sum_le_sum
  intro i _
  have h1 := row_sq h (F.e i) x
  rw [F.eigen, mul_pow] at h1
  unfold step at h1
  unfold keep
  split
  · rename_i hi
    have h2 : r ^ 2 ≤ F.val i ^ 2 := by simpa using pow_le_pow_left₀ hr hi 2
    have h3 := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right h2 (sq_nonneg (F.e i x))).trans h1) (abs_nonneg (F.val i))
    rw [mul_left_comm]
    refine h3.trans_eq ?_
    rw [← mul_avg]
    exact avg_congr fun _ _ => mul_left_comm _ _ _
  · simp

theorem g_estimate (h : Bounds w T) (hm : Majorant w C ε T) (hr : 0 ≤ r)
    (he : 2 * ε ≤ r ^ 2) :
    r ^ 4 * dot w univ (F.g r) (F.g r) ≤ 2 * C * F.energy r ^ 2 := by
  have h1 : r ^ 2 * dot w univ (F.g r) (F.g r) ≤ form w T univ univ (F.g r) (F.g r) := by
    rw [form_step, dot, dot, ← mul_avg]
    apply avg_le h.hw
    intro x _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (F.g_lower h hr x) (F.g_nn _ _)
  have h2 := h1.trans (hm.weighted h.hw _ (F.g_nn _))
  have h3 : r ^ 2 * dot w univ (F.g r) (F.g r) ≤ 2 * C * avg w univ (F.g r) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right he (dot_nonneg h.hw univ (F.g r))]
  have h4 := pow_le_pow_left₀ (mul_nonneg hr (avg_nonneg h.hw (fun _ _ => F.g_nn r _)))
    (F.g_mean_le r) 2
  linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg r),
    mul_le_mul_of_nonneg_left h4 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hm.nonneg)]

theorem keep_pair (r : ℝ) :
    total w (fun x y => T x y * diag F.e (F.keep r) x y) univ univ = F.energy r := by
  rw [total_diag_prod]
  apply sum_congr rfl
  intro i _
  rw [F.eig_form]
  unfold keep
  split <;> ring

theorem energy_estimate (h : Bounds w T) (hcomp : Majorant w C ε T)
    (hm : mass w (univ : Finset α) ≤ 2) (r : ℝ) :
    F.energy r ^ 2 ≤ 2 * (C * F.energy r + ε * dot w univ (F.g r) (F.g r)) := by
  let J := diag F.e (F.keep r)
  have hp : ∀ x ∈ (univ : Finset α), ∀ y ∈ (univ : Finset α), 0 ≤ T x y * J x y ^ 2 :=
    fun _ _ _ _ => mul_nonneg (h.nonneg _ _) (sq_nonneg _)
  have hc := total_cauchy (T := fun x y => T x y * J x y) (F := T) h.hw
    (fun _ _ _ _ => h.nonneg _ _) hp (fun _ _ _ _ => by ring_nf; exact le_rfl)
  have hm' : total w T univ univ ≤ 2 := (h.edges_mass univ univ).trans hm
  have hj := hcomp.diag_sq h.hw F.e (F.keep r)
  rw [F.diag_sq] at hj
  rw [← F.keep_pair r]
  conv_rhs => rw [F.keep_pair r]
  exact hc.trans (mul_le_mul hm' hj (total_nonneg h.hw hp) (by norm_num))

/-- Uniform trace bound for the kernel of the truncated square. -/
theorem energy_le (h : Bounds w T) (hcomp : Majorant w C ε T)
    (hm : mass w (univ : Finset α) ≤ 2) (hr : 0 < r)
    (he : 2 * ε ≤ r ^ 2) (he' : 8 * C * ε ≤ r ^ 4) :
    F.energy r ≤ 4 * C := by
  have h1 := F.g_estimate h hcomp hr.le he
  have h2 : 4 * ε * dot w univ (F.g r) (F.g r) ≤ F.energy r ^ 2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hr 4)
    linarith [mul_le_mul_of_nonneg_left h1 hcomp.eps,
      mul_le_mul_of_nonneg_right he' (sq_nonneg (F.energy r))]
  have h3 := F.energy_estimate h hcomp hm r
  by_contra! h4
  have hp : 0 < F.energy r := lt_trans (by linarith [hcomp.Cpos]) h4
  linarith [mul_lt_mul_of_pos_right h4 hp]

end Frame

end Chowla.Paths

end

/-! ## The truncated two-step kernel on arbitrary rectangles -/

section

open Finset
namespace Chowla.Paths

variable {α : Type*} {w r : ℝ} {T : α → α → ℝ}

theorem dot_mono (hw : 0 ≤ w) {s t : Finset α} (hs : s ⊆ t) (f : α → ℝ) :
    dot w s f f ≤ dot w t f f :=
  avg_mono hw hs fun _ _ => mul_self_nonneg _

theorem dot_sq_unit (w : ℝ) (s : Finset α) :
    dot w s (fun _ => 1) (fun _ => 1) = mass w s := by simp [dot]

namespace Frame
variable [Fintype α] [DecidableEq α] (F : Frame w T)

/-- Kernel with the squares of the retained eigenvalues as its spectral coefficients. -/
def K (r : ℝ) := diag F.e (fun i => F.keep r i ^ 2)

/-- Diagonal of the truncated square kernel with one added. -/
def a (r : ℝ) (x : α) := 1 + F.K r x x

theorem K_symm (r : ℝ) (x y : α) : F.K r x y = F.K r y x := diag_symm _ _ _ _

theorem trace_K (r : ℝ) : avg w univ (fun x => F.K r x x) = F.energy r :=
  F.diag_trace _

theorem mean_a (r : ℝ) :
    avg w univ (F.a r) = mass w (univ : Finset α) + F.energy r := by
  unfold a
  rw [avg_add, avg_const, mul_one, F.trace_K]

theorem K_diag (r : ℝ) (x : α) : 0 ≤ F.K r x x :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (mul_self_nonneg _)

theorem a_ge (r : ℝ) (x : α) : 1 ≤ F.a r x := le_add_of_nonneg_right (F.K_diag r x)

theorem a_pos (r : ℝ) (x : α) : 0 < F.a r x := zero_lt_one.trans_le (F.a_ge r x)

theorem K_sq (r : ℝ) (x y : α) : F.K r x y ^ 2 ≤ F.a r x * F.a r y := by
  refine le_trans (b := F.K r x x * F.K r y y) ?_
    (mul_le_mul (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_left zero_le_one)
      (F.K_diag _ y) (F.a_pos _ x).le)
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun _ _ => mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
  · exact fun _ _ => mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
  · intro i _
    exact le_of_eq (by ring)

theorem K_le (r : ℝ) (x y : α) : F.K r x y ≤ F.a r x * F.a r y := by
  have hp := one_le_mul_of_one_le_of_one_le (F.a_ge r x) (F.a_ge r y)
  nlinarith [F.K_sq r x y]

theorem parseval_set (s : Finset α) (f : α → ℝ) :
    ∑ i, dot w s (F.e i) f ^ 2 = dot w s f f := by
  have h := F.parseval (fun x => ind s x * f x) (fun x => ind s x * f x)
  rw [dot_ind_self] at h
  simpa only [dot_ind_mul, sq] using h

theorem tail_eq (r : ℝ) :
    (fun x y => two w T x y - F.K r x y) =
      diag F.e (fun i => F.val i ^ 2 - F.keep r i ^ 2) := by
  rw [F.two_eq]
  funext x y
  simp only [K, diag, sub_mul, sum_sub_distrib]

theorem tail_coef (r : ℝ) (i : α) :
    |F.val i ^ 2 - F.keep r i ^ 2| ≤ r ^ 2 := by
  unfold keep
  split
  · simpa using sq_nonneg r
  · rename_i hi
    have h := pow_le_pow_left₀ (abs_nonneg (F.val i)) (le_of_not_ge hi) 2
    simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero, abs_of_nonneg (sq_nonneg (F.val i)),
      sq_abs] using h

/-- The estimate also applies to signed integrands on disjoint subsets. -/
theorem tail_form (r : ℝ) (s t : Finset α) (f g : α → ℝ) :
    |form w (fun x y => two w T x y - F.K r x y) s t f g| ≤
      r ^ 2 / 2 * (dot w s f f + dot w t g g) := by
  rw [F.tail_eq, form_diag, ← F.parseval_set s f, ← F.parseval_set t g, ← sum_add_distrib,
    mul_sum]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
  intro i _
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right (F.tail_coef r i) (abs_nonneg _)).trans ?_
  generalize dot w s (F.e i) f = b
  generalize dot w t (F.e i) g = c
  have he : |b * c| ≤ (b ^ 2 + c ^ 2) / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (b + c), sq_nonneg (b - c)]
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg r)]

theorem K_mass (r : ℝ) (s : Finset α) :
    edges w (two w T) s s - r ^ 2 * mass w s ≤ edges w (F.K r) s s := by
  have h := F.tail_form r s s (fun _ => 1) (fun _ => 1)
  rw [form_sub, form_ones, form_ones, dot_sq_unit] at h
  linarith [(le_abs_self _).trans h]

theorem dot_div_a (hw : 0 ≤ w) (r : ℝ) (i : α) (s : Finset α) :
    dot w s (fun x => F.e i x / F.a r x) (fun x => F.e i x / F.a r x) ≤ 1 := by
  refine le_trans ?_ ((dot_mono hw (subset_univ s) (F.e i)).trans_eq (F.unit _))
  apply avg_le hw
  intro x _
  rw [div_mul_div_comm]
  exact div_le_self (mul_self_nonneg _) (one_le_mul_of_one_le_of_one_le (F.a_ge _ _) (F.a_ge _ _))

theorem tail_weighted (hw : 0 ≤ w) (r : ℝ) (s t : Finset α) :
    total w (fun x y => (F.K r x y - two w T x y) *
      (F.K r x y / (F.a r x * F.a r y))) s t ≤ r ^ 2 * F.energy r := by
  let u := fun i x => F.e i x / F.a r x
  let c := fun i => F.keep r i ^ 2
  have hdiag (x y : α) : F.K r x y / (F.a r x * F.a r y) = diag u c x y := by
    unfold K diag
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    unfold u c
    rw [div_mul_div_comm, ← mul_div_assoc, div_eq_mul_inv]
  simp_rw [hdiag]
  rw [total_diag_prod, energy, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm (r ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have ht := F.tail_form r s t (u i) (u i)
  rw [form_sub] at ht ⊢
  have h1 : dot w s (u i) (u i) + dot w t (u i) (u i) ≤ 2 := by
    linarith [show dot w s (u i) (u i) ≤ 1 from F.dot_div_a hw r i s,
      show dot w t (u i) (u i) ≤ 1 from F.dot_div_a hw r i t]
  linarith [(abs_le.mp ht).1, mul_le_mul_of_nonneg_left h1 (sq_nonneg r)]

end Frame
end Chowla.Paths

end

open Finset
namespace Chowla.Paths.Frame

variable {α : Type*} [Fintype α] [DecidableEq α] {w r C ε h κ L : ℝ}
  {T : α → α → ℝ} (F : Frame w T)

/-- This normalization avoids a bound on the largest diagonal entry. -/
def ratio (r : ℝ) (x y : α) : ℝ :=
  F.K r x y ^ 2 / (F.a r x * F.a r y)

theorem ratio_nn (r : ℝ) (x y : α) : 0 ≤ F.ratio r x y :=
  div_nonneg (sq_nonneg _) (mul_nonneg (F.a_pos _ _).le (F.a_pos _ _).le)

theorem ratio_le (r : ℝ) (x y : α) : F.ratio r x y ≤ 1 :=
  (div_le_one (mul_pos (F.a_pos _ _) (F.a_pos _ _))).mpr (F.K_sq _ _ _)

theorem ratio_symm (r : ℝ) (x y : α) : F.ratio r x y = F.ratio r y x := by
  rw [ratio, ratio, F.K_symm r x y, mul_comm (F.a r x)]

/-- Indicator of a pair in `A` whose normalized interaction reaches `h`. -/
def threshold (r h : ℝ) (A : Finset α) (x y : α) : ℝ :=
  if x ∈ A ∧ y ∈ A ∧ h ≤ F.ratio r x y then 1 else 0

theorem relation (r h : ℝ) (A : Finset α) : Relation (F.threshold r h A) A where
  symm x y := by
    simp only [threshold, F.ratio_symm r x y, and_left_comm]
  bits x y := by unfold threshold; split <;> simp
  support x y hxy := by
    unfold threshold at hxy
    split at hxy
    · exact (by assumption : x ∈ A ∧ y ∈ A ∧ h ≤ F.ratio r x y).1
    · simp at hxy

theorem detects (ht : Bounds w T) (r h : ℝ) (A : Finset α) :
    Detects w T (F.threshold r h A) h (r ^ 2 * F.energy r) := by
  intro s t
  have hd (x y : α) : h * F.threshold r h A x y ≤ F.ratio r x y := by
    unfold threshold
    split
    · rename_i hi
      simpa using hi.2.2
    · simpa using F.ratio_nn r x y
  have hr (x y : α) : F.ratio r x y ≤ two w T x y +
      (F.K r x y - two w T x y) * (F.K r x y / (F.a r x * F.a r y)) := by
    have hl : F.K r x y / (F.a r x * F.a r y) ≤ 1 :=
      (div_le_one (mul_pos (F.a_pos r x) (F.a_pos r y))).mpr (F.K_le r x y)
    have hc := mul_le_of_le_one_right (ht.two.nonneg x y) hl
    rw [ratio, sq, mul_div_assoc, sub_mul]
    linarith
  change h * total w (F.threshold r h A) s t ≤ total w (two w T) s t + _
  rw [← mul_total]
  refine le_trans ?_ (add_le_add le_rfl (F.tail_weighted ht.hw r s t))
  rw [← total_add]
  exact edges_le ht.hw fun x _ y _ => (hd x y).trans (hr x y)

theorem ratio_cauchy (hw : 0 ≤ w) (r : ℝ) (A : Finset α) :
    edges w (F.K r) A A ^ 2 ≤ edges w (F.ratio r) A A * (avg w A (F.a r)) ^ 2 := by
  rw [sq (avg _ _ _), ← total_prod]
  apply total_cauchy hw
  · exact fun _ _ _ _ => F.ratio_nn _ _ _
  · exact fun _ _ _ _ => (mul_pos (F.a_pos _ _) (F.a_pos _ _)).le
  · intro x _ y _
    rw [ratio, div_mul_cancel₀ _ (mul_pos (F.a_pos r x) (F.a_pos r y)).ne']

theorem ratio_threshold (hw : 0 ≤ w) (hm : mass w (univ : Finset α) ≤ 2)
    (r : ℝ) (hh : 0 ≤ h) (A : Finset α) :
    edges w (F.ratio r) A A ≤ edges w (F.threshold r h A) univ univ + 4 * h := by
  have h1 : total w (F.ratio r) A A ≤
      total w (fun x y => F.threshold r h A x y + h) A A := by
    apply edges_le hw
    intro x hx y hy
    unfold threshold
    split
    · exact (F.ratio_le r x y).trans (le_add_of_nonneg_right hh)
    · rename_i hn
      have hh' : ¬ h ≤ F.ratio r x y := fun hh' => hn ⟨hx, hy, hh'⟩
      simpa using (lt_of_not_ge hh').le
  rw [total_add w A A _ (fun _ _ => h), total_const] at h1
  refine h1.trans (add_le_add ?_ ?_)
  · have hd := F.relation r h A
    exact (avg_mono hw (subset_univ A) fun _ _ => hd.deg_nn hw _ A).trans
      (avg_le hw fun x _ => avg_mono hw (subset_univ A) fun _ _ => hd.nonneg _ _)
  · have hA := (mass_mono hw (subset_univ A)).trans hm
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [mass_nonneg hw A]) hh

theorem threshold_dense (hw : 0 ≤ w) (hm : mass w (univ : Finset α) ≤ 2)
    (hc : 1 ≤ C) (hh : 0 ≤ h) (hE : F.energy r ≤ 4 * C) (A : Finset α)
    (hl : 0 ≤ L) (hL : L ≤ edges w (two w T) A A - r ^ 2 * mass w A)
    (hk : (4 * κ + 4 * h) * (2 + 4 * C) ^ 2 ≤ L ^ 2) :
    4 * κ ≤ edges w (F.threshold r h A) univ univ := by
  have hc' := hL.trans (F.K_mass r A)
  have hl' := (pow_le_pow_left₀ hl hc' 2).trans (F.ratio_cauchy hw r A)
  have ha : avg w A (F.a r) ≤ 2 + 4 * C := by
    refine (avg_mono hw (subset_univ A) (fun x _ => (F.a_pos r x).le)).trans ?_
    rw [F.mean_a]
    exact add_le_add hm hE
  have hb := pow_le_pow_left₀ (avg_nonneg hw fun x _ => (F.a_pos r x).le) ha 2
  have hd := mul_le_mul (F.ratio_threshold hw hm r hh A) hb (sq_nonneg _)
    ((total_nonneg (T := F.ratio r) (s := A) (t := A) hw fun _ _ _ _ => F.ratio_nn _ _ _).trans
      (F.ratio_threshold hw hm r hh A))
  have hf := le_of_mul_le_mul_right ((hk.trans hl').trans hd)
    (sq_pos_of_pos (by linarith : 0 < 2 + 4 * C))
  linarith

include F in
/-- The spectral estimate and the column argument combined, including explicit
numerical requirements on the comparison and rectangle errors. -/
theorem paths (ht : Bounds w T) (hcomp : Majorant w C ε T)
    (hm : mass w (univ : Finset α) ≤ 2) (A : Finset α)
    (hr : 0 < r) (he : 2 * ε ≤ r ^ 2) (he' : 8 * C * ε ≤ r ^ 4)
    (hl : 0 ≤ L) (hL : L ≤ edges w (two w T) A A - r ^ 2 * mass w A)
    (hk : 0 < κ) (hh : 0 ≤ h)
    (hd : (4 * κ + 4 * h) * (2 + 4 * C) ^ 2 ≤ L ^ 2)
    {σ v : ℝ} (hs : 0 < σ) (hv : 0 ≤ v) (hvs : 100 * v ≤ κ * σ ^ 2)
    (he'' : 64 * C * r ^ 2 ≤ h * v * σ ^ 2) :
    ∃ U ⊆ A, κ ≤ mass w U ∧ PathBound w T U σ ((h * v * σ ^ 2 / 8) ^ 2 / 2) := by
  have hE := F.energy_le ht hcomp hm hr he he'
  have he3 : 16 * (r ^ 2 * F.energy r) ≤ h * v * σ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hE (sq_nonneg r)]
  exact four_step_of_detects ht hm (F.relation r h A) (F.detects ht r h A)
    (F.threshold_dense ht.hw hm hcomp.Cpos hh hE A hl hL hd) hk hs hv hh hvs he3

end Chowla.Paths.Frame

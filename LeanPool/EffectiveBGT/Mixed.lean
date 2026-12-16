/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Prices

/-! # Mixed in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}

open Classical in
/-- The condition that nonzero coordinates lie in a specified local power. -/
def Supported (n : ℕ) (b : Window L A → ℝ) : Prop :=
  ∀ x, b x ≠ 0 → x.val ∈ L.power A n

open Classical in
/-- Subtract the pullback by a permutation from the original vector. -/
def delta {ι : Type} (σ : Equiv.Perm ι) (b : ι → ℝ) : ι → ℝ :=
  fun x => b x - b (σ.symm x)

variable (h : L.Covered K A)
include h

open Classical in
omit [Fintype (Window L A)] in
theorem delta_support (hg : g ∈ L.power A 4) (ext : Extends g σ)
    {b : Window L A → ℝ} (hb : Supported 7 b) : Supported 11 (delta σ b) := by
  intro x nz
  by_cases eq : b x = 0
  · have p := hb (σ.symm x) (by intro e; exact nz (by simp [delta, eq, e]))
    have m := ext _ (pad h p (by decide) (by decide))
    rw [Equiv.apply_symm_apply] at m
    exact joined h hg p (by decide) m
  exact pad h (hb x eq) (by decide) (by decide)

open Classical in
omit [Fintype (Window L A)] in
theorem kernel_move (hg : g ∈ L.power A 4) (ext : Extends g σ)
    (x y : Window L A) (hy : y.val ∈ L.power A 11) :
    L.kernel A (σ.symm x) y = L.kernel A x (σ y) := by
  have py := ext y (pad h hy (by decide) (by decide))
  have eq : L.Edge A (σ.symm x) y ↔ L.Edge A x (σ y) := by
    by_cases hx : x.val ∈ L.power A 36
    · simpa using edge_shift h (pad h hg (by decide) (by decide)) ext (σ.symm x) y
        (by simpa using hx) (pad h hy (by decide) (by decide))
    constructor
    · intro e
      obtain ⟨a, ha, m⟩ := reverse_edge h (x := σ.symm x) (y := y) e
      have p := joined h hy (letter ha h) (by decide) m
      have t := ext _ (pad h p (by decide) (by decide))
      rw [Equiv.apply_symm_apply] at t
      exact False.elim (hx (pad h (joined h hg p (by decide) t) (by decide) (by decide)))
    · intro e
      obtain ⟨a, ha, m⟩ := reverse_edge h (x := x) (y := σ y) e
      have p := joined h hg hy (by decide) py
      exact False.elim (hx (pad h (joined h p (letter ha h) (by decide) m) (by decide) (by decide)))
  simp only [kernel, of_apply, eq]

open Classical in
theorem kernel_commute (hg : g ∈ L.power A 4) (ext : Extends g σ)
    {b : Window L A → ℝ} (hb : Supported 11 b) :
    delta σ (L.kernel A *ᵥ b) = L.kernel A *ᵥ delta σ b := by
  funext x
  simp only [delta, mulVec, dotProduct, mul_sub, sum_sub_distrib]
  congr 1
  rw [← Equiv.sum_comp σ (fun y => L.kernel A x y * b (σ.symm y))]
  apply sum_congr rfl
  intro y _
  rw [Equiv.symm_apply_apply]
  by_cases e : b y = 0
  · simp [e]
  rw [kernel_move h hg ext x y (hb y e)]

open Classical in
omit [Fintype (Window L A)] in
theorem shifted_entry (ext : Extends g σ)
    (x y : Window L A) (hy : y.val ∈ L.power A 16) :
    (∃ z, L.mul g y z ∧ L.Edge A x z) ↔ L.Edge A x (σ y) := by
  have p := ext y (pad h hy (by decide) (by decide))
  exact ⟨fun ⟨_, m, e⟩ => L.unique m p ▸ e, fun e => ⟨_, p, e⟩⟩

open Classical in
theorem difference_apply (hg : g ∈ L.power A 4) (ext : Extends g σ)
    {b : Window L A → ℝ} (hb : Supported 11 b) :
    difference L A g *ᵥ b = -delta σ (L.kernel A *ᵥ b) := by
  funext x
  simp only [Pi.neg_apply, delta, neg_sub, mulVec, dotProduct]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  by_cases e : b y = 0
  · simp [e]
  have hy := hb y e
  have py : y.val ∈ L.power A 16 := pad h hy (by decide) (by decide)
  rw [kernel_move h hg ext x y hy, ← sub_mul]
  by_cases hx : x.val ∈ L.power A 16
  · simp only [difference, of_apply, ite_eq_left (And.intro hx py), shifted_entry h ext x y py,
      kernel]
  have none : ∀ z : Window L A, z.val ∈ L.power A 15 → ¬ L.Edge A x z := by
    intro z hz edge
    obtain ⟨a, ha, m⟩ := reverse_edge h (x := x) (y := z) edge
    exact hx (pad h (joined h hz (letter ha h) (by decide) m) (by decide) (by decide))
  have p := ext y (pad h hy (by decide) (by decide))
  simp [difference, hx, kernel, none y (pad h hy (by decide) (by decide)),
    none (σ y) (joined h hg hy (by decide) p)]

open Classical in
theorem smooth_bound (hg : g ∈ shifts L A K) (ext : Extends g σ)
    {b : Window L A → ℝ} (hb : Supported 11 b) :
    normSq (delta σ (L.kernel A *ᵥ b)) ≤ ((272 * (unitCost K : ℝ))⁻¹) ^ 2 * normSq b := by
  have a := hg.2 b
  rw [difference_apply h hg.1 ext hb] at a
  simpa only [normSq, Pi.neg_apply, neg_sq] using a

open Classical in
theorem mixed_bound {v : G} {τ : Equiv.Perm (Window L A)}
    (hg : g ∈ shifts L A K) (ext : Extends g σ)
    (hv : v ∈ L.power A 4) (ev : Extends v τ)
    {b : Window L A → ℝ} (hb : Supported 7 b) :
    normSq (delta σ (delta τ (L.kernel A *ᵥ b))) ≤
      ((272 * (unitCost K : ℝ))⁻¹) ^ 2 * normSq (delta τ b) := by
  have hs : Supported 11 b := fun x e => pad h (hb x e) (by decide) (by decide)
  rw [kernel_commute h hv ev hs]
  exact smooth_bound h hg ext (delta_support h hv ev hb)
end BGT.Local.Paths

namespace BGT.Local.Paths
open Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

open Classical in
theorem op_transpose {ι : Type} [Fintype ι] {M : Matrix ι ι ℝ} {c : ℝ}
    (b : OpSq M c) : OpSq Mᵀ c := by
  intro v
  let u := Mᵀ *ᵥ v
  have eq : normSq u = v ⬝ᵥ (M *ᵥ u) := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
    simp only [normSq, dotProduct, sq, u]
  have e : normSq u ^ 2 ≤ normSq v * (c * normSq u) := by
    calc
      _ = (v ⬝ᵥ (M *ᵥ u)) ^ 2 := congrArg (· ^ 2) eq
      _ ≤ normSq v * normSq (M *ᵥ u) := sum_mul_sq_le_sq_mul_sq univ v _
      _ ≤ _ := mul_le_mul_of_nonneg_left (b u) (by unfold normSq; positivity)
  by_cases p : 0 < normSq u
  · exact le_of_mul_le_mul_right (by convert e using 1 <;> dsimp [u] <;> ring) p
  have z : normSq u = 0 := le_antisymm (le_of_not_gt p) (by unfold normSq; positivity)
  have q := b v
  exact z.le.trans ((show 0 ≤ normSq (M *ᵥ v) by unfold normSq; positivity).trans q)

variable (h : L.Covered K A)
include h

open Classical in
theorem diff_transpose {g : G} (hg : g ∈ L.power A 4) :
    difference L A (L.inv g) = (difference L A g)ᵀ := by
  ext x y
  by_cases p : x.val ∈ L.power A 16 ∧ y.val ∈ L.power A 16
  · obtain ⟨z, hz, m⟩ := join h (inverse_power h hg (by decide)) p.2 (by decide)
    obtain ⟨t, ht, n⟩ := join h hg p.1 (by decide)
    let u : Window L A := ⟨z, pad h hz (by decide) (by decide)⟩
    let v : Window L A := ⟨t, pad h ht (by decide) (by decide)⟩
    have e : (∃ a, L.mul (L.inv g) y a ∧ L.Edge A x a) ↔
        (∃ a, L.mul g x a ∧ L.Edge A y a) := by
      constructor
      · rintro ⟨a, ma, ea⟩
        rw [L.unique ma m] at ea
        obtain ⟨b, hb, q⟩ := reverse_edge h (x := x) (y := u) ea
        obtain ⟨d, _, r⟩ := join h y.property (letter hb h) (by decide)
        obtain ⟨c, _, s⟩ := join h hg hz (by decide)
        have iden := L.assoc (L.rightInv g) m (L.left _) s
        subst c
        exact ⟨t, n, b, hb, L.assoc s q r n ▸ r⟩
      · rintro ⟨a, ma, ea⟩
        rw [L.unique ma n] at ea
        obtain ⟨b, hb, q⟩ := reverse_edge h (x := y) (y := v) ea
        obtain ⟨d, _, r⟩ := join h x.property (letter hb h) (by decide)
        have s := cancel_shift h (pad h hg (by decide) (by decide)) v.property n
        exact ⟨z, m, b, hb, L.assoc s q r m ▸ r⟩
    have ex : L.Edge A x y ↔ L.Edge A y x :=
      ⟨fun a => reverse_edge h (x := x) (y := y) a, fun a => reverse_edge h (x := y) (y := x) a⟩
    simp only [difference, transpose_apply, of_apply, kernel, e, ex, p.1, p.2]
  · have q := mt And.symm p
    simp only [difference, transpose_apply, of_apply, ite_eq_right p, ite_eq_right q]

open Classical in
theorem shifts_inv [Fintype (Window L A)] {g : G} (hg : g ∈ shifts L A K) :
    L.inv g ∈ shifts L A K := by
  refine ⟨inverse_power h hg.1 (by decide),?_⟩
  rw [diff_transpose h hg.1]
  exact op_transpose hg.2

open Classical in
theorem inv_mul_four {x y z : G} (hx : x ∈ L.power A 4) (hy : y ∈ L.power A 4)
    (m : L.mul x y z) : L.mul (L.inv y) (L.inv x) (L.inv z) := by
  obtain ⟨t, ht, q⟩ := join h (inverse_power h hy (by decide))
    (inverse_power h hx (by decide)) (by decide)
  obtain ⟨u, _, s⟩ := join h ht hx (by decide)
  have e := L.assoc q (L.leftInv x) s (L.right _)
  subst u
  obtain ⟨r, _, p⟩ := join h ht (joined h hx hy (by decide) m) (by decide)
  have eq := L.assoc s m (L.leftInv y) p
  subst r
  rwa [inverse_of_left p]

open Classical in
theorem run_inv [Fintype (Window L A)] {g : G} {n : ℕ}
    (run : Run L (shifts L A K) g n) :
    Run L (shifts L A K) (L.inv g) n := by
  intro i hi lim
  obtain ⟨z, hz, ⟨v, ve, vs, vz, vm⟩⟩ := run i hi lim
  have ii : ∀ a, L.inv (L.inv a) = a := fun a => inverse_of_left (L.rightInv a)
  let rev := fun w : List G => w.reverse.map L.inv
  have rr : rev (List.replicate i (L.inv g)) = List.replicate i g := by
    simp [rev, List.map_replicate, ii]
  have sm : ∀ a b c, a ++ b ++ c = List.replicate i g → v b ∈ L.power A 4 := by
    intro a b c eq
    by_cases e : b = []
    · rw [e, ve]
      exact pad h (letter h.1.1 h) (by decide) (by decide)
    have len := congrArg List.length eq
    simp only [List.length_append, List.length_replicate] at len
    have l := List.length_pos_of_ne_nil e
    obtain ⟨x, hx, px⟩ := run b.length l (by omega)
    have bb : b = List.replicate b.length g := by
      apply List.ext_getElem
      · simp
      intro j hj _
      have mem : b[j] ∈ a ++ b ++ c := by simp [List.getElem_mem]
      rw [eq] at mem
      simpa using (List.mem_replicate.mp mem).2
    have pb : L.Product b (v b) := by
      refine ⟨v, ve, vs, rfl,?_⟩
      intro d f k t w
      apply vm (a ++ d) f k (t ++ c)
      rw [← eq, ← w]
      simp [List.append_assoc]
    exact (pb.unique L (bb.symm ▸ px)).symm ▸ hx.1
  refine ⟨_, shifts_inv h hz, fun w => L.inv (v (rev w)), by simp [rev, ve, inverse_of_left
      (L.left L.e)],
    fun x => by simp [rev, vs, ii], by simp only [rr, vz],?_⟩
  intro a b c d eq
  have m : rev d ++ rev c ++ rev b ++ rev a = List.replicate i g := by
    rw [← rr, ← eq]
    simp [rev, List.append_assoc]
  have q := inv_mul_four h (sm (rev d) (rev c) (rev b ++ rev a)
    (by rw [← List.append_assoc]; exact m)) (sm _ _ _ m) (vm _ _ _ _ m)
  simpa only [rev, List.reverse_append, List.map_append] using q

open Classical in
theorem price_inv [Fintype (Window L A)] (N : ℕ) (g : G) :
    price L (shifts L A K) N (L.inv g) = price L (shifts L A K) N g := by
  let V := shifts L A K
  have le : ∀ a, longest L V N a ≤ longest L V N (L.inv a) := by
    intro a
    obtain ⟨l, r, _⟩ := longest_spec L V N a
    exact (longest_spec L V N (L.inv a)).2.2 _ l (run_inv h r)
  have e := le (L.inv g)
  rw [inverse_of_left (L.rightInv g)] at e
  unfold price
  rw [le_antisymm e (le g)]
end BGT.Local.Paths
namespace BGT.Local.Paths
open Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}

open Classical in
/-- The truncated distance weight on the ambient window at the factorial radius. -/
def cutoffWeight (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget)
    (N : ℕ) (x : Window L A) : ℝ :=
  weight L A (shifts L A K) (price L (shifts L A K) N) N.factorial x.val

variable (h : L.Covered K A)
include h

open Classical in
theorem weight_supp {N : ℕ} (pos : 0 < N) : Supported 7 (cutoffWeight L A K N) :=
  fun x nz => weight_support h (V := shifts L A K) (Nat.factorial_pos N)
    (fun v hv => (price_spec L pos v hv).2.2) (fun _ hv => hv.1) x.val nz

open Classical in
theorem price_lipschitz {N : ℕ} (pos : 0 < N) (hg : g ∈ shifts L A K)
    (ext : Extends g σ) (x : Window L A) :
    let V := shifts L A K
    let w := price L V N
    |delta σ (cutoffWeight L A K N) x| ≤ (w g : ℝ) / radius L A V w N.factorial := by
  let V := shifts L A K
  let w := price L V N
  have hw : ∀ a ∈ V, 0 < w a := fun a ha => (price_spec L pos a ha).2.2
  have small : V ⊆ L.power A 4 := fun _ e => e.1
  have s := weight_supp h (K := K) pos
  by_cases a : (σ.symm x).val ∈ L.power A 60
  · have m := ext _ a
    rw [Equiv.apply_symm_apply] at m
    have r := cancel_shift h (pad h hg.1 (by decide) (by decide)) x.property m
    have u := weight_edge h (Nat.factorial_pos N) hw small (shifts_inv h hg) r
    have eq : w (L.inv g) = w g := price_inv h N g
    rw [eq] at u
    exact abs_sub_le_iff.mpr ⟨u, weight_edge h (Nat.factorial_pos N) hw small hg m⟩
  · have q : cutoffWeight L A K N (σ.symm x) = 0 :=
      Classical.byContradiction fun nz => a (pad h (s _ nz) (by decide) (by decide))
    have p : cutoffWeight L A K N x = 0 := by
      by_contra nz
      have b := back_active h (pad h hg.1 (by decide) (by decide)) ext
        (x := σ.symm x) (by rw [Equiv.apply_symm_apply]; exact pad h (s _ nz) (by decide) (by
            decide))
      exact a b
    simp only [delta, p, q, sub_zero, abs_zero]
    positivity

open Classical in
omit h [Fintype (Window L A)] in
theorem first_size (K : Budget) :
    2 * (multiplier (param K) (branch K) 6 : ℝ) ≤
      2 * (param K : ℝ) ^ 4 * (branch K : ℝ) ^ 2 := by
  have b : (branch K : ℝ) ≤ param K := by exact_mod_cast branch_le K
  simp only [show multiplier (param K) (branch K) 6 = param K ^ 3 * branch K ^ 3 from rfl,
    Nat.cast_mul, Nat.cast_pow]
  linarith only [mul_le_mul_of_nonneg_right b
    (by positivity : 0 ≤ (param K : ℝ) ^ 3 * (branch K : ℝ) ^ 2)]

open Classical in
omit h [Fintype (Window L A)] in
theorem broad_size (K : Budget) :
    2 * (multiplier (param K) (branch K) 23 : ℝ) ≤ (spread K : ℝ) ^ 2 := by
  change 2 * ((param K ^ 5 * branch K ^ 18 : ℕ) : ℝ) ≤ _
  unfold spread
  push_cast
  linarith only [mul_le_mul_of_nonneg_right (param_big K)
    (by positivity : 0 ≤ (param K : ℝ) ^ 5 * (branch K : ℝ) ^ 18)]

open Classical in
theorem norm_control (hK : 1 ≤ K.base) {b : Window L A → ℝ} {c : ℝ} {i : ℕ}
    (hi : i + 3 ≤ 200) {d : ℝ} (hd : 2 * (multiplier (param K) (branch K) i : ℝ) ≤ d)
    (σ : Equiv.Perm (Window L A))
    (supp : ∀ x, b x ≠ 0 → x ∈ patch L A i ∨ σ.symm x ∈ patch L A i)
    (bd : ∀ x, |b x| ≤ c) : normSq b ≤ d * A.card * c ^ 2 := by
  let S := patch L A i
  let B := S ∪ S.image σ
  have size : B.card ≤ 2 * S.card := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have big : (B.card : ℝ) ≤ d * A.card := by
    have e := Nat.cast_le (α := ℝ) |>.mpr size
    rw [Nat.cast_mul, Nat.cast_ofNat] at e
    apply (e.trans (mul_le_mul_of_nonneg_left (patch_size h hK hi) (by norm_num))).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hd (by positivity)
  unfold normSq
  rw [← sum_subset (subset_univ B) (by
    intro x _ hx
    have z : b x = 0 := by
      by_contra nz
      apply hx
      exact mem_union.mpr ((supp x nz).imp_right fun a =>
        mem_image.mpr ⟨_, a, σ.apply_symm_apply x⟩)
    rw [z, zero_pow (by decide : 2 ≠ 0)])]
  apply (sum_le_sum (s := B) (fun x _ => (sq_abs (b x)).symm.le.trans
    (pow_le_pow_left₀ (abs_nonneg _) (bd x) 2))).trans
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right big (sq_nonneg _)

open Classical in
omit h in
theorem delta_patch {b : Window L A → ℝ} {i : ℕ}
    (hb : Supported (i + 1) b) (x : Window L A) (nz : delta σ b x ≠ 0) :
    x ∈ patch L A i ∨ σ.symm x ∈ patch L A i := by
  by_cases z : b x = 0
  · exact .inr (mem_filter.mpr ⟨mem_univ _, hb _ (fun e => nz (by simp [delta, z, e]))⟩)
  exact .inl (mem_filter.mpr ⟨mem_univ _, hb _ z⟩)
end BGT.Local.Paths

namespace BGT.Local.Paths
open Matrix Finset Spectral
variable {ι : Type} [Fintype ι]

open Classical in
/-- Average the first difference over an orbit segment. The error term
uses the mixed differences only at times strictly below the endpoint. -/
theorem average_delta (σ : Equiv.Perm ι) (b : ι → ℝ) (j : ℕ)
    {E D : ℝ} (last : normSq (delta (σ ^ j) b) ≤ E)
    (mix : ∀ i < j, normSq (delta (σ ^ i) (delta σ b)) ≤ D) :
    (j : ℝ) ^ 2 * normSq (delta σ b) ≤ 2 * E + 2 * (j : ℝ) ^ 2 * D := by
  let d := delta σ b
  let r := fun i => delta (σ ^ i) d
  have telesc : ∀ k : ℕ, ∀ x, ∑ i ∈ range k, d ((σ ^ i).symm x) =
      delta (σ ^ k) b x := by
    intro k x
    induction k with
    | zero => simp [delta, pull_end]
    | succ k ih =>
      rw [sum_range_succ, ih, pow_succ]
      change (b x - b ((σ ^ k).symm x)) + (b ((σ ^ k).symm x) - b (σ.symm ((σ ^ k).symm x))) = b x
          - b (σ.symm ((σ ^ k).symm x))
      ring
  have eq (x : ι) : (j : ℝ) * d x = delta (σ ^ j) b x + ∑ i ∈ range j, r i x := by
    change _ = _ + ∑ i ∈ range j, (d x - d ((σ ^ i).symm x))
    rw [sum_sub_distrib, telesc, sum_const, card_range, nsmul_eq_mul]
    ring
  have est (x : ι) : ((j : ℝ) * d x) ^ 2 ≤ 2 * (delta (σ ^ j) b x) ^ 2 +
      2 * (j : ℝ) * ∑ i ∈ range j, r i x ^ 2 := by
    have a := sum_mul_sq_le_sq_mul_sq (range j) (fun _ => (1 : ℝ)) (fun i => r i x)
    simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at a
    rw [eq]
    nlinarith [sq_nonneg (delta (σ ^ j) b x - ∑ i ∈ range j, r i x)]
  have s := sum_le_sum (s := univ) (fun x _ => est x)
  simp only [mul_pow, ← mul_sum, sum_add_distrib] at s
  rw [sum_comm (s := univ) (t := range j)] at s
  have t : ∑ i ∈ range j, normSq (r i) ≤ (j : ℝ) * D := by
    simpa using (sum_le_sum (s := range j) (fun i hi => mix i (mem_range.mp hi)))
  refine s.trans (add_le_add (mul_le_mul_of_nonneg_left last (by norm_num)) ?_)
  rw [show 2 * (j : ℝ) ^ 2 * D = 2 * j * (j * D) by ring]
  exact mul_le_mul_of_nonneg_left t (by positivity)
end BGT.Local.Paths

namespace BGT.Local.Paths
open Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}
variable (h : L.Covered K A)
include h

open Classical in
omit [Fintype (Window L A)] in
theorem power_action (hg : g ∈ L.power A 4) (ext : Extends g σ)
    {i : ℕ} {z : G} (p : L.Product (List.replicate i g) z)
    (r : Run L (L.power A 4) g i) (x : Window L A) (hx : x.val ∈ L.power A 36) :
    L.mul z x ((σ ^ i) x) := by
  induction i generalizing z with
  | zero =>
    rw [p.nil L, pow_zero]
    exact L.left _
  | succ i ih =>
    obtain ⟨a, b, pa, pb, m⟩ := p.cut L [g] (List.replicate i g) (by simp [List.replicate_succ])
    rw [pa.single L] at m
    have sm : b ∈ L.power A 4 := by
      by_cases e : i = 0
      · subst i
        rw [pb.nil L]
        exact pad h (letter h.1.1 h) (by decide) (by decide)
      obtain ⟨y, hy, q⟩ := r i (by omega) (by omega)
      rwa [pb.unique L q]
    have t := ih pb (fun j hj jl => r j hj (by omega))
    have s := ext _ (pad h (joined h sm hx (by decide) t) (by decide) (by decide))
    obtain ⟨y, _, u⟩ := join h (joined h hg sm (by decide) m) hx (by decide)
    rw [pow_succ', Equiv.Perm.mul_apply]
    rw [L.assoc m t u s] at u
    exact u

open Classical in
theorem delta_power {j : ℕ} (hg : g ∈ shifts L A K) (ext : Extends g σ)
    (r : Run L (shifts L A K) g j) {i : ℕ} (hi : 0 < i) (le : i ≤ j) :
    ∃ z ∈ shifts L A K, ∃ τ : Equiv.Perm (Window L A), Extends z τ ∧
      ∀ b : Window L A → ℝ, Supported 36 b → delta (σ ^ i) b = delta τ b := by
  obtain ⟨z, hz, p⟩ := r i hi le
  obtain ⟨τ, et⟩ := extend_shift h (pad h hz.1 (by decide) (by decide))
  refine ⟨z, hz, τ, et,?_⟩
  intro b hb
  have eq : ∀ y, b y ≠ 0 → (σ ^ i) y = τ y := by
    intro y hy
    have rs : Run L (L.power A 4) g i := by
      intro k lo up
      obtain ⟨v, hv, q⟩ := r k lo (up.trans le)
      exact ⟨v, hv.1, q⟩
    exact Subtype.ext (L.unique (power_action h hg.1 ext p rs y (hb y hy))
      (et y (pad h (hb y hy) (by decide) (by decide))))
  funext x
  unfold delta
  by_cases a : b ((σ ^ i).symm x) = 0
  · by_cases c : b (τ.symm x) = 0
    · rw [a, c]
    have w := eq _ c
    rw [Equiv.apply_symm_apply] at w
    rw [(Equiv.symm_apply_eq _).mpr w.symm]
  have w := eq _ a
  rw [Equiv.apply_symm_apply] at w
  rw [(Equiv.eq_symm_apply _).mpr w.symm]
end BGT.Local.Paths

namespace BGT.Local.Paths
open Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}

open Classical in
/-- The first averaging estimate from §2, before taking square roots. -/
theorem weighted_smoothing (hK : 1 ≤ K.base) (h : L.Covered K A)
    {N : ℕ} (pos : 0 < N) (hg : g ∈ shifts L A K) (ext : Extends g σ) :
    let V := shifts L A K
    let w := price L V N
    let R := radius L A V w N.factorial
    let u := smooth L A V w N.factorial
    normSq (delta σ u) ≤ 4 * ((272 * (unitCost K : ℝ))⁻¹) ^ 2 * (2 * (param K : ℝ) ^ 4 * (branch K
        : ℝ) ^ 2) * A.card * ((w g : ℝ) / R) ^ 2 := by
  let V := shifts L A K
  let w := price L V N
  let R := radius L A V w N.factorial
  let j := longest L V N g
  let f := cutoffWeight L A K N
  let u := smooth L A V w N.factorial
  let c := (w g : ℝ) / R
  let E := ((272 * (unitCost K : ℝ))⁻¹) ^ 2 * ((2 * (param K : ℝ) ^ 4 * (branch K : ℝ) ^ 2) *
      A.card)
  have hw : ∀ a ∈ V, 0 < w a := fun a ha => (price_spec L pos a ha).2.2
  have r := (longest_spec L V N g).2.1
  have hj : 0 < j := (price_spec L pos g hg).1
  have hs : Supported 7 f := weight_supp h pos
  have hu : Supported 8 u := smooth_support h (Nat.factorial_pos N) hw (fun _ hv => hv.1)
  have su : Supported 36 u := fun x p => pad h (hu x p) (by decide) (by decide)
  have sd : Supported 36 (delta σ u) := by
    intro x nz
    by_cases e : u x = 0
    · have p := hu (σ.symm x) (by intro z; exact nz (by simp [delta, e, z]))
      have t := ext _ (pad h p (by decide) (by decide))
      rw [Equiv.apply_symm_apply] at t
      exact pad h (joined h hg.1 p (by decide) t) (by decide) (by decide)
    exact su x e
  have last : normSq (delta (σ ^ j) u) ≤ E := by
    obtain ⟨z, hz, τ, et, eq⟩ := delta_power h hg ext r hj le_rfl
    rw [eq u su]
    have nf : normSq f ≤ (2 * (param K : ℝ) ^ 4 * (branch K : ℝ) ^ 2) * A.card := by
      rw [← mul_one ((2 * (param K : ℝ) ^ 4 * (branch K : ℝ) ^ 2) * A.card), ← show (1 : ℝ) ^ 2 =
          1 by norm_num]
      apply norm_control h hK (i := 6) (by decide) (first_size K) σ (fun x nz => .inl
          (mem_filter.mpr ⟨mem_univ _, hs x nz⟩))
      intro x
      have a := weight_mem h (Nat.factorial_pos N) hw x.val
      exact (abs_of_nonneg a.1).le.trans a.2
    exact (smooth_bound h hz et (b := f) (fun x p => pad h (hs x p) (by decide) (by decide))).trans
      (mul_le_mul_of_nonneg_left nf (sq_nonneg _))
  have mix : ∀ i < j, normSq (delta (σ ^ i) (delta σ u)) ≤ E * c ^ 2 := by
    intro i hi
    by_cases e : i = 0
    · subst i
      calc
        normSq (delta (σ ^ 0) (delta σ u)) = 0 := by
          simp [normSq, delta, pull_end]
        _ ≤ E * c ^ 2 := by
          unfold E
          positivity
    obtain ⟨z, hz, τ, et, eq⟩ := delta_power h hg ext r (show 0 < i by omega) hi.le
    rw [eq _ sd]
    have nf : normSq (delta σ f) ≤ (2 * (param K : ℝ) ^ 4 * (branch K : ℝ) ^ 2) * A.card * c ^ 2 :=
      norm_control h hK (i := 6) (by decide) (first_size K) σ (delta_patch hs) (price_lipschitz h
          pos hg ext)
    unfold E
    rw [mul_assoc _ ((2 * (param K : ℝ) ^ 4 * (branch K : ℝ) ^ 2) * A.card)]
    exact (mixed_bound h hz et hg.1 ext hs).trans (mul_le_mul_of_nonneg_left nf (sq_nonneg _))
  have av := average_delta σ u j last mix
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr (radius_pos h (Nat.factorial_pos N) hw)
  have rc : R ≤ N.factorial := least_le (.inl rfl)
  have pc : 1 ≤ (j : ℝ) * c := by
    unfold c
    rw [← mul_div_assoc, one_le_div hr, mul_comm]
    exact_mod_cast rc.trans_eq (price_spec L pos g hg).2.1.symm
  have pe : 0 ≤ E := by unfold E; positivity
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one pc 2) pe
  rw [one_pow, mul_one, mul_pow] at a
  change normSq (delta σ u) ≤ _ * c ^ 2
  apply le_of_mul_le_mul_left _ (show 0 < (j : ℝ) ^ 2 by positivity)
  refine av.trans ?_
  unfold E at *
  linarith only [a]
end BGT.Local.Paths

namespace BGT.Local.Paths
open Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

open Classical in
/-- Simultaneous leakage bound linear in the normalized step price
after taking square roots. No estimate on the radius is assumed. -/
theorem priced_leakage (hK : 1 ≤ K.base) (h : L.Covered K A) (N : ℕ) (pos : 0 < N) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    have V := shifts L A K
    have w := price L V N
    have R := radius L A V w N.factorial
    have u := smooth L A V w N.factorial
    have a := (6 * (param K : ℝ))⁻¹
    have P := projection (hermitian h u) (2 * a)
    have Q := projection (hermitian h u) a
    ∀ g ∈ V, ∃ σ : Equiv.Perm (Window L A), Extends g σ ∧
      OpSq ((1 - Q) * shift σ * P) (1152 / (272 * (param K : ℝ)) ^ 2 * ((w g : ℝ) / R) ^ 2) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  let V := shifts L A K
  let w := price L V N
  let u := smooth L A V w N.factorial
  let a := (6 * (param K : ℝ))⁻¹
  have hp : 0 < (param K : ℝ) := Nat.cast_pos.mpr (param_pos K)
  have ap : 0 < a := by unfold a; positivity
  obtain ⟨_, _, hu, _, su⟩ := capped h N pos
  dsimp only
  intro g hg
  have gz := pad h hg.1 (n := 12) (by decide) (by decide)
  obtain ⟨σ, ext⟩ := extend_shift h gz
  refine ⟨σ, ext, op_of_mass ?_⟩
  have b := separated (hermitian h u) a (2 * a) a ap.le
    (fun _ e => by rw [← two_mul]; exact e.le) (shift σ)
  have c := comm_bound h u hu (fun x z => pad h (su x z) (by decide) (by decide)) gz ext
  have e : (∑ i, (u i - u (σ i)) ^ 2) = normSq (delta σ u) := by
    unfold normSq
    rw [← Equiv.sum_comp σ (fun i => delta σ u i ^ 2)]
    exact sum_congr rfl fun i _ => by simp [delta, sub_sq_comm]
  rw [e] at c
  have sm := weighted_smoothing hK h pos hg ext
  have hn := card_pos h
  apply le_of_mul_le_mul_left _ (pow_pos ap 2)
  apply (b.trans c).trans
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sm
    (by positivity : 0 ≤ (A.card : ℝ)⁻¹)) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
  have bp : 0 < (branch K : ℝ) := Nat.cast_pos.mpr (branch_pos K)
  unfold a unitCost
  push_cast
  field_simp
  ring
end BGT.Local.Paths

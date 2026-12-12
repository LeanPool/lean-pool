/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Fourier.Basic
public import LeanPool.YuHalfStability.QStab.Analysis.DFun

/-!
# Compression ((M) Lemma 7.2; blueprint A1)

For Boolean `f`, the compressions `S_i f = s_i f + x_i |d_i f|` make `f` monotone without increasing
`E Ψ(T_ρ f)` for even concave `Ψ`; for strictly concave `Ψ` and `0 < ρ < 1`, equality forces `f` to
be a
reflection of its full compression. We need it for `Ψ = D` (and `ψ = D - 1`, which differs by a
constant).

The downstream consequence of the compression inequality is proved here from the effect of
one-coordinate compression. See Lemma 4.4 and Appendix B of the published paper.

## Proof outline (helpers in the namespace `QStab.Compression`)

* (a) `compress_of_true`, `compress_of_false`: `S_i f` is the max (at `x_i = 1`) / min (at `x_i =
-1`)
  of the two restrictions; hence `isBoolean_compress`, `monoIn_compress_self`, `monoIn_compress`
  (monotonicity in `x_j`, `j ≠ i`, is preserved), and `E_compress` (via `secS_compress` and
  `E_secS : E (s_i u) = E u`).
* (b) `T_sgn_mul`: if `g` does not depend on `x_i` then `T_ρ (x_i g) = ρ x_i T_ρ g`, and
`indepAt_T`:
  `T_ρ g` does not depend on `x_i`. Hence `T_decomp`: `T_ρ h = σ + ρ x_i δ` with `σ = T_ρ s_i h`,
  `δ = T_ρ d_i h`, and `E_comp_T_eq`: `E Ψ(T_ρ h) = E[(Ψ(σ + ρδ) + Ψ(σ - ρδ))/2]`. For `S_i f` the
  same holds with `δ♯ = T_ρ |d_i f|` (`secS_compress`, `secD_compress`), and `|δ| ≤ δ♯`
  (`abs_T_le_T_abs`), `σ ± ρδ♯ ∈ [-1, 1]` (`compress_bounds`). The two-point inequality
  `two_point_le` (concavity; evenness of `Ψ` is not needed) gives `E_T_compress_le`; the strict
  versions `abs_T_lt_T_abs`, `two_point_lt` give `E_T_compress_lt` when `d_i f` takes both values
  `±1` and `0 < ρ < 1`.
* (c) `compress_eq_or`: otherwise `S_i f ∈ {f, f ∘ R_i}`.
* Iteration over `Finset.univ.toList` (`compressList`): `monotone_of_monoIn` turns monotonicity in
  every coordinate into `Monotone`; in the equality case every step is an equality
  (`eq_reflect_of_E_T_compressList_eq`) and the reflections compose into one mask
  (`reflectMask_comp`). `compression_general` is the result for any `Ψ` concave on `[-1, 1]`
  (strictly concave for the equality case); `compression_main` is the case `Ψ = D`.
-/

@[expose] public section

namespace QStab

namespace Compression

open Finset

variable {ι : Type*}

/-! ## Reflections and Boolean facts -/

theorem reflectMask_false (x : ι → Bool) : reflectMask (fun _ => false) x = x := by
  funext j; simp [reflectMask]

theorem reflectMask_comp (m m' : ι → Bool) (x : ι → Bool) :
    reflectMask m (reflectMask m' x) = reflectMask (fun j => xor (m' j) (m j)) x := by
  funext j; simp [reflectMask]

theorem isBounded_of_isBoolean {f : (ι → Bool) → ℝ} (hf : IsBoolean f) : IsBounded f := by
  intro x
  rcases hf x with h | h <;> rw [h] <;> norm_num

theorem kfac_nonneg {ρ : ℝ} (h0 : -1 ≤ ρ) (h1 : ρ ≤ 1) (a b : Bool) : 0 ≤ kfac ρ a b := by
  unfold kfac; split_ifs <;> linarith

theorem kfac_pos {ρ : ℝ} (h0 : -1 < ρ) (h1 : ρ < 1) (a b : Bool) : 0 < kfac ρ a b := by
  unfold kfac; split_ifs <;> linarith

theorem kfac_add_kfac_not (ρ : ℝ) (a b : Bool) : kfac ρ a b + kfac ρ a (!b) = 1 := by
  cases a <;> cases b <;> simp [kfac] <;> ring

theorem kfac_mul_sgn (ρ : ℝ) (a b : Bool) :
    kfac ρ a b * sgn b + kfac ρ a (!b) * sgn (!b) = ρ * sgn a := by
  cases a <;> cases b <;> simp [kfac, sgn] <;> ring

section NoFintype

variable [DecidableEq ι]

/-! ## Reflection of a single coordinate -/

/-- The mask of the single coordinate `i`. -/
def unitMask (i : ι) : ι → Bool := fun j => decide (j = i)

/-- The reflection `R_i` of the single coordinate `i`. -/
def flipAt (i : ι) (x : ι → Bool) : ι → Bool := reflectMask (unitMask i) x

theorem flipAt_apply_self (i : ι) (x : ι → Bool) : flipAt i x i = !x i := by
  simp [flipAt, reflectMask, unitMask]

theorem flipAt_apply_of_ne {i j : ι} (h : j ≠ i) (x : ι → Bool) : flipAt i x j = x j := by
  simp [flipAt, reflectMask, unitMask, h]

theorem flipAt_eq_update (i : ι) (x : ι → Bool) : flipAt i x = Function.update x i (!x i) := by
  funext j
  by_cases h : j = i
  · subst h; simp [flipAt_apply_self]
  · rw [flipAt_apply_of_ne h, Function.update_of_ne h]

theorem flipAt_flipAt (i : ι) (x : ι → Bool) : flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [flipAt_apply_self]
  · rw [flipAt_apply_of_ne h, flipAt_apply_of_ne h]

/-! ## Functions not depending on a coordinate -/

/-- `g` does not depend on the coordinate `i`. -/
def IndepAt (i : ι) (g : (ι → Bool) → ℝ) : Prop :=
  ∀ x b, g (Function.update x i b) = g x

theorem IndepAt.flipAt_eq {i : ι} {g : (ι → Bool) → ℝ} (hg : IndepAt i g) (x : ι → Bool) :
    g (flipAt i x) = g x := by
  rw [flipAt_eq_update]; exact hg x _

theorem indepAt_of_flipAt {i : ι} {g : (ι → Bool) → ℝ} (hg : ∀ x, g (flipAt i x) = g x) :
    IndepAt i g := by
  intro x b
  by_cases hb : b = x i
  · rw [hb, Function.update_eq_self]
  · have : b = !x i := by cases b <;> cases h : x i <;> simp_all
    rw [this, ← flipAt_eq_update, hg]

theorem secS_update (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) (b : Bool) :
    secS i f (Function.update x i b) = secS i f x := by
  simp [secS, Function.update_idem]

theorem secD_update (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) (b : Bool) :
    secD i f (Function.update x i b) = secD i f x := by
  simp [secD, Function.update_idem]

theorem indepAt_secS (i : ι) (f : (ι → Bool) → ℝ) : IndepAt i (secS i f) := secS_update i f

theorem indepAt_secD (i : ι) (f : (ι → Bool) → ℝ) : IndepAt i (secD i f) := secD_update i f

/-- `f = s_i f + x_i d_i f`. -/
theorem secS_add_secD (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    secS i f x + sgn (x i) * secD i f x = f x := by
  unfold secS secD
  cases h : x i
  · have : Function.update x i false = x := by rw [← h, Function.update_eq_self]
    rw [this]; simp only [sgn, Bool.false_eq_true, ite_false]; ring
  · have : Function.update x i true = x := by rw [← h, Function.update_eq_self]
    rw [this]; simp only [sgn, ite_true]; ring

theorem secS_eq_flipAt (i : ι) (u : (ι → Bool) → ℝ) (x : ι → Bool) :
    secS i u x = (u x + u (flipAt i x)) / 2 := by
  unfold secS
  rw [flipAt_eq_update]
  cases h : x i
  · have : Function.update x i false = x := by rw [← h, Function.update_eq_self]
    simp only [Bool.not_false]
    rw [this]; ring
  · have : Function.update x i true = x := by rw [← h, Function.update_eq_self]
    simp only [Bool.not_true]
    rw [this]

/-! ## The compression `S_i f = s_i f + x_i |d_i f|` -/

theorem compress_update (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) (b : Bool) :
    compress i f (Function.update x i b) = secS i f x + sgn b * |secD i f x| := by
  simp [compress, secS_update, secD_update, Function.update_self]

theorem secS_compress (i : ι) (f : (ι → Bool) → ℝ) : secS i (compress i f) = secS i f := by
  funext x
  rw [secS, compress_update, compress_update]
  simp only [sgn, Bool.false_eq_true, ite_false, ite_true]
  ring

theorem secD_compress (i : ι) (f : (ι → Bool) → ℝ) :
    secD i (compress i f) = fun x => |secD i f x| := by
  funext x
  rw [secD, compress_update, compress_update]
  simp only [sgn, Bool.false_eq_true, ite_false, ite_true]
  ring

/-- At a point with `x_i = 1`, `S_i f` is the maximum of the two restrictions. -/
theorem compress_of_true (i : ι) (f : (ι → Bool) → ℝ) {x : ι → Bool} (hx : x i = true) :
    compress i f x = max (f (Function.update x i true)) (f (Function.update x i false)) := by
  unfold compress secS secD
  rw [hx]
  simp only [sgn, ite_true, one_mul]
  rcases le_total (f (Function.update x i true)) (f (Function.update x i false)) with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

/-- At a point with `x_i = -1`, `S_i f` is the minimum of the two restrictions. -/
theorem compress_of_false (i : ι) (f : (ι → Bool) → ℝ) {x : ι → Bool} (hx : x i = false) :
    compress i f x = min (f (Function.update x i true)) (f (Function.update x i false)) := by
  unfold compress secS secD
  rw [hx]
  simp only [sgn, Bool.false_eq_true, ite_false, neg_one_mul]
  rcases le_total (f (Function.update x i true)) (f (Function.update x i false)) with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

/-- (M) Lemma 7.2 (a): `S_i f` is Boolean. -/
theorem isBoolean_compress {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (i : ι) :
    IsBoolean (compress i f) := by
  intro x
  cases hx : x i
  · rw [compress_of_false i f hx]
    rcases min_choice (f (Function.update x i true)) (f (Function.update x i false)) with h | h <;>
      rw [h] <;> exact hf _
  · rw [compress_of_true i f hx]
    rcases max_choice (f (Function.update x i true)) (f (Function.update x i false)) with h | h <;>
      rw [h] <;> exact hf _

/-! ## Monotonicity in a coordinate -/

/-- `f` is nondecreasing in the coordinate `j`. -/
def MonoIn (j : ι) (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x, f (Function.update x j false) ≤ f (Function.update x j true)

/-- (M) Lemma 7.2 (a): `S_i f` is nondecreasing in `x_i`. -/
theorem monoIn_compress_self (i : ι) (f : (ι → Bool) → ℝ) : MonoIn i (compress i f) := by
  intro x
  rw [compress_update, compress_update]
  simp only [sgn, Bool.false_eq_true, ite_false, ite_true]
  linarith [abs_nonneg (secD i f x)]

/-- (M) Lemma 7.2 (a): `S_i` preserves monotonicity in `x_j` for `j ≠ i`. -/
theorem monoIn_compress {i j : ι} (hji : j ≠ i) {f : (ι → Bool) → ℝ} (hf : MonoIn j f) :
    MonoIn j (compress i f) := by
  intro x
  have h0 : (Function.update x j false) i = x i := Function.update_of_ne (Ne.symm hji) _ _
  have h1 : (Function.update x j true) i = x i := Function.update_of_ne (Ne.symm hji) _ _
  cases hx : x i
  · rw [compress_of_false i f (h0.trans hx), compress_of_false i f (h1.trans hx)]
    simp only [Function.update_comm hji]
    exact min_le_min (hf _) (hf _)
  · rw [compress_of_true i f (h0.trans hx), compress_of_true i f (h1.trans hx)]
    simp only [Function.update_comm hji]
    exact max_le_max (hf _) (hf _)

/-- For Boolean `f`, `d_i f ∈ {1, 0, -1}`. -/
theorem secD_mem {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (i : ι) (x : ι → Bool) :
    secD i f x = 1 ∨ secD i f x = 0 ∨ secD i f x = -1 := by
  unfold secD
  rcases hf (Function.update x i true) with h1 | h1 <;>
    rcases hf (Function.update x i false) with h2 | h2 <;> rw [h1, h2] <;> norm_num

/-- (M) Lemma 7.2 (c): if `d_i f` does not take both values `±1`, then `S_i f ∈ {f, f ∘ R_i}`. -/
theorem compress_eq_or {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (i : ι)
    (h : ¬ ((∃ y, secD i f y = 1) ∧ (∃ y, secD i f y = -1))) :
    (∀ x, compress i f x = f x) ∨ (∀ x, compress i f x = f (flipAt i x)) := by
  by_cases h1 : ∃ y, secD i f y = 1
  · left
    intro x
    have habs : |secD i f x| = secD i f x := by
      rcases secD_mem hf i x with h' | h' | h'
      · rw [h']; norm_num
      · rw [h']; norm_num
      · exact absurd ⟨h1, x, h'⟩ h
    rw [compress, habs, secS_add_secD]
  · right
    intro x
    have habs : |secD i f x| = -secD i f x := by
      rcases secD_mem hf i x with h' | h' | h'
      · exact absurd ⟨x, h'⟩ h1
      · rw [h']; norm_num
      · rw [h']; norm_num
    rw [compress, habs, ← secS_add_secD i f (flipAt i x), (indepAt_secS i f).flipAt_eq,
      (indepAt_secD i f).flipAt_eq, flipAt_apply_self]
    cases x i <;> simp [sgn]

/-! ## Iterated compression -/

/-- Compression along all coordinates of a list (the last one first). -/
noncomputable def compressList (l : List ι) (f : (ι → Bool) → ℝ) : (ι → Bool) → ℝ :=
  l.foldr compress f

theorem compressList_nil (f : (ι → Bool) → ℝ) : compressList ([] : List ι) f = f := rfl

theorem compressList_cons (i : ι) (l : List ι) (f : (ι → Bool) → ℝ) :
    compressList (i :: l) f = compress i (compressList l f) := rfl

theorem isBoolean_compressList {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (l : List ι) :
    IsBoolean (compressList l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact isBoolean_compress ih i

theorem monoIn_compressList (f : (ι → Bool) → ℝ) (l : List ι) :
    ∀ j ∈ l, MonoIn j (compressList l f) := by
  induction l with
  | nil => intro j hj; simp at hj
  | cons i l ih =>
    intro j hj
    rw [compressList_cons]
    by_cases hji : j = i
    · subst hji; exact monoIn_compress_self j _
    · exact monoIn_compress hji (ih j ((List.mem_cons.1 hj).resolve_left hji))

end NoFintype

variable [DecidableEq ι]

/-- A function nondecreasing in every coordinate is monotone for the product order. -/
theorem monotone_of_monoIn [Finite ι] {g : (ι → Bool) → ℝ} (hg : ∀ j, MonoIn j g) : Monotone g := by
  let := Fintype.ofFinite ι
  intro x y hxy
  suffices H : ∀ s : Finset ι, ∀ z : ι → Bool, z ≤ y → (∀ j, j ∉ s → z j = y j) → g z ≤ g y from
    H Finset.univ x hxy (fun j hj => absurd (Finset.mem_univ j) hj)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z _ hz
    have : z = y := funext fun j => hz j (Finset.notMem_empty j)
    rw [this]
  | insert a s ha ih =>
    intro z hzy hz
    have h1 : g z ≤ g (Function.update z a (y a)) := by
      by_cases hza : z a = y a
      · rw [← hza, Function.update_eq_self]
      · have hlt : z a < y a := lt_of_le_of_ne (hzy a) hza
        obtain ⟨h0, h1⟩ := Bool.lt_iff.1 hlt
        rw [h1]
        calc g z = g (Function.update z a false) := by rw [← h0, Function.update_eq_self]
          _ ≤ g (Function.update z a true) := hg a z
    have h2 : g (Function.update z a (y a)) ≤ g y := by
      apply ih
      · intro j
        by_cases hj : j = a
        · subst hj; simp
        · rw [Function.update_of_ne hj]; exact hzy j
      · intro j hj
        by_cases hja : j = a
        · subst hja; simp
        · rw [Function.update_of_ne hja]
          exact hz j (by simp [hja, hj])
    exact h1.trans h2

variable [Fintype ι]

/-! ## Sums and expectations under `R_i` -/

theorem sum_comp_flipAt (i : ι) (F : (ι → Bool) → ℝ) : ∑ y, F (flipAt i y) = ∑ y, F y :=
  Fintype.sum_bijective (flipAt i) (Function.Involutive.bijective (flipAt_flipAt i)) _ _
    (fun _ => rfl)

theorem sum_eq_half_sum_add_flipAt (i : ι) (F : (ι → Bool) → ℝ) :
    ∑ y, F y = (1 / 2) * ∑ y, (F y + F (flipAt i y)) := by
  rw [Finset.sum_add_distrib, sum_comp_flipAt i F]; ring

/-- Averaging over `x_i` does not change the expectation. -/
theorem E_secS (i : ι) (u : (ι → Bool) → ℝ) : E (secS i u) = E u := by
  have h1 : secS i u = fun x => (1 / 2 : ℝ) * (u x + u (reflectMask (unitMask i) x)) := by
    funext x; rw [secS_eq_flipAt]; simp only [flipAt]; ring
  rw [h1, E_smul, E_add, E_comp_reflectMask]
  ring

/-- (M) Lemma 7.2 (a): `E S_i f = E f`. -/
theorem E_compress (i : ι) (f : (ι → Bool) → ℝ) : E (compress i f) = E f := by
  rw [← E_secS i (compress i f), secS_compress, E_secS]

theorem E_compressList (f : (ι → Bool) → ℝ) (l : List ι) : E (compressList l f) = E f := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [compressList_cons, E_compress, ih]

/-! ## The noise operator and the coordinate `i` -/

theorem T_eq_half (ρ : ℝ) (i : ι) (h : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ h x = (1 / 2) * ∑ y, ((∏ j, kfac ρ (x j) (y j)) * h y +
      (∏ j, kfac ρ (x j) (flipAt i y j)) * h (flipAt i y)) :=
  sum_eq_half_sum_add_flipAt i _

/-- The key identity: if `g` does not depend on `x_i`, then `T_ρ (x_i g) = ρ x_i T_ρ g`. -/
theorem T_sgn_mul (ρ : ℝ) (i : ι) {g : (ι → Bool) → ℝ} (hg : IndepAt i g) (x : ι → Bool) :
    T ρ (fun y => sgn (y i) * g y) x = ρ * sgn (x i) * T ρ g x := by
  rw [T_eq_half ρ i, T_eq_half ρ i g, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have hK : ∀ z : ι → Bool, ∏ j, kfac ρ (x j) (z j) =
      kfac ρ (x i) (z i) * ∏ j ∈ univ.erase i, kfac ρ (x j) (z j) := fun z =>
    (Finset.mul_prod_erase univ (fun j => kfac ρ (x j) (z j)) (mem_univ i)).symm
  have hP : ∏ j ∈ univ.erase i, kfac ρ (x j) (flipAt i y j) =
      ∏ j ∈ univ.erase i, kfac ρ (x j) (y j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [flipAt_apply_of_ne (ne_of_mem_erase hj)]
  rw [hK y, hK (flipAt i y), hP, flipAt_apply_self, hg.flipAt_eq]
  linear_combination
    (1 / 2 * (∏ j ∈ univ.erase i, kfac ρ (x j) (y j)) * g y) * kfac_mul_sgn ρ (x i) (y i) -
    (1 / 2 * ρ * sgn (x i) * (∏ j ∈ univ.erase i, kfac ρ (x j) (y j)) * g y) *
      kfac_add_kfac_not ρ (x i) (y i)

/-- If `g` does not depend on `x_i`, neither does `T_ρ g`. -/
theorem indepAt_T {i : ι} {g : (ι → Bool) → ℝ} (hg : IndepAt i g) (ρ : ℝ) :
    IndepAt i (T ρ g) := by
  apply indepAt_of_flipAt
  intro x
  have h := T_comp_reflectMask ρ (unitMask i) g x
  have h2 : (fun y => g (reflectMask (unitMask i) y)) = g := funext fun y => hg.flipAt_eq y
  rw [h2] at h
  exact h.symm

/-- `T_ρ h = σ + ρ x_i δ` with `σ = T_ρ s_i h`, `δ = T_ρ d_i h`. -/
theorem T_decomp (ρ : ℝ) (i : ι) (h : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ h x = T ρ (secS i h) x + ρ * sgn (x i) * T ρ (secD i h) x := by
  have e : h = fun y => secS i h y + sgn (y i) * secD i h y :=
    funext fun y => (secS_add_secD i h y).symm
  conv_lhs => rw [e]
  rw [T_add, T_sgn_mul ρ i (indepAt_secD i h)]

theorem T_update_true (ρ : ℝ) (i : ι) (h : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ h (Function.update x i true) = T ρ (secS i h) x + ρ * T ρ (secD i h) x := by
  rw [T_decomp ρ i h, Function.update_self, indepAt_T (indepAt_secS i h) ρ x true,
    indepAt_T (indepAt_secD i h) ρ x true]
  simp only [sgn, ite_true, mul_one]

theorem T_update_false (ρ : ℝ) (i : ι) (h : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ h (Function.update x i false) = T ρ (secS i h) x - ρ * T ρ (secD i h) x := by
  rw [T_decomp ρ i h, Function.update_self, indepAt_T (indepAt_secS i h) ρ x false,
    indepAt_T (indepAt_secD i h) ρ x false]
  simp only [sgn, Bool.false_eq_true, ite_false]
  ring

/-- Averaging over `x_i`: `E Ψ(T_ρ h) = E[(Ψ(σ + ρδ) + Ψ(σ - ρδ))/2]`. -/
theorem E_comp_T_eq (Ψ : ℝ → ℝ) (ρ : ℝ) (i : ι) (h : (ι → Bool) → ℝ) :
    E (fun x => Ψ (T ρ h x)) = E (fun x => (Ψ (T ρ (secS i h) x + ρ * T ρ (secD i h) x) +
      Ψ (T ρ (secS i h) x - ρ * T ρ (secD i h) x)) / 2) := by
  refine (E_secS i (fun x => Ψ (T ρ h x))).symm.trans ?_
  congr 1
  funext x
  simp only [secS]
  rw [T_update_true, T_update_false]

/-- Positivity of the kernel: `|T_ρ g| ≤ T_ρ |g|` for `|ρ| ≤ 1`. -/
theorem abs_T_le_T_abs {ρ : ℝ} (h0 : -1 ≤ ρ) (h1 : ρ ≤ 1) (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    |T ρ g x| ≤ T ρ (fun y => |g y|) x := by
  simp only [T]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro y _
  rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun j _ => kfac_nonneg h0 h1 _ _)]

/-- Strict positivity of the kernel: if `g` takes both values `1` and `-1` and `|ρ| < 1`, then
`|T_ρ g| < T_ρ |g|` everywhere. -/
theorem abs_T_lt_T_abs {ρ : ℝ} (h0 : -1 < ρ) (h1 : ρ < 1) {g : (ι → Bool) → ℝ}
    {y₁ y₂ : ι → Bool} (hy₁ : g y₁ = 1) (hy₂ : g y₂ = -1) (x : ι → Bool) :
    |T ρ g x| < T ρ (fun y => |g y|) x := by
  have hK : ∀ y : ι → Bool, 0 < ∏ j, kfac ρ (x j) (y j) := fun y =>
    Finset.prod_pos fun j _ => kfac_pos h0 h1 _ _
  rw [abs_lt]
  constructor
  · have : 0 < T ρ (fun y => |g y|) x + T ρ g x := by
      simp only [T]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_pos' (fun y _ => ?_) ⟨y₁, Finset.mem_univ _, ?_⟩
      · rw [← mul_add]; exact mul_nonneg (hK y).le (by linarith [neg_abs_le (g y)])
      · rw [← mul_add, hy₁]; norm_num; exact hK y₁
    linarith
  · have : 0 < T ρ (fun y => |g y|) x - T ρ g x := by
      simp only [T]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_pos' (fun y _ => ?_) ⟨y₂, Finset.mem_univ _, ?_⟩
      · rw [← mul_sub]; exact mul_nonneg (hK y).le (by linarith [le_abs_self (g y)])
      · rw [← mul_sub, hy₂]; norm_num; exact hK y₂
    linarith

/-! ## Concavity: the two-point inequality -/

/-- For `Ψ` concave on `[-1,1]`, `w ↦ Ψ(c + w) + Ψ(c - w)` is nonincreasing in `|w|` on
`[-(1 - |c|), 1 - |c|]`. -/
theorem two_point_le {Ψ : ℝ → ℝ} (hΨ : ConcaveOn ℝ (Set.Icc (-1) 1) Ψ) {c w₁ w₂ : ℝ}
    (hw : |w₁| ≤ w₂) (hp : c + w₂ ∈ Set.Icc (-1 : ℝ) 1) (hm : c - w₂ ∈ Set.Icc (-1 : ℝ) 1) :
    Ψ (c + w₂) + Ψ (c - w₂) ≤ Ψ (c + w₁) + Ψ (c - w₁) := by
  obtain ⟨hw1, hw2⟩ := abs_le.1 hw
  rcases ((abs_nonneg w₁).trans hw).eq_or_lt with h0 | hpos
  · have h1 : w₁ = 0 := by linarith
    rw [h1, ← h0]
  · obtain ⟨t, ht⟩ : ∃ t, t = (w₂ + w₁) / (2 * w₂) := ⟨_, rfl⟩
    have hw₂ : w₂ ≠ 0 := ne_of_gt hpos
    have htw : t * (2 * w₂) = w₂ + w₁ := by rw [ht]; field_simp
    have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (by linarith) (by linarith)
    have ht1 : 0 ≤ 1 - t := by rw [ht, sub_nonneg, div_le_one (by linarith)]; linarith
    have i₁ := hΨ.2 hp hm ht0 ht1 (by ring)
    have i₂ := hΨ.2 hm hp ht0 ht1 (by ring)
    have e₁ : t • (c + w₂) + (1 - t) • (c - w₂) = c + w₁ := by
      simp only [smul_eq_mul]; linear_combination htw
    have e₂ : t • (c - w₂) + (1 - t) • (c + w₂) = c - w₁ := by
      simp only [smul_eq_mul]; linear_combination -htw
    rw [e₁] at i₁
    rw [e₂] at i₂
    simp only [smul_eq_mul] at i₁ i₂
    linarith

/-- Strict version of `two_point_le` for strictly concave `Ψ` and `|w₁| < w₂`. -/
theorem two_point_lt {Ψ : ℝ → ℝ} (hΨ : StrictConcaveOn ℝ (Set.Icc (-1) 1) Ψ) {c w₁ w₂ : ℝ}
    (hw : |w₁| < w₂) (hp : c + w₂ ∈ Set.Icc (-1 : ℝ) 1) (hm : c - w₂ ∈ Set.Icc (-1 : ℝ) 1) :
    Ψ (c + w₂) + Ψ (c - w₂) < Ψ (c + w₁) + Ψ (c - w₁) := by
  obtain ⟨hw1, hw2⟩ := abs_lt.1 hw
  have hpos : 0 < w₂ := (abs_nonneg w₁).trans_lt hw
  obtain ⟨t, ht⟩ : ∃ t, t = (w₂ + w₁) / (2 * w₂) := ⟨_, rfl⟩
  have hw₂ : w₂ ≠ 0 := ne_of_gt hpos
  have htw : t * (2 * w₂) = w₂ + w₁ := by rw [ht]; field_simp
  have ht0 : 0 < t := by rw [ht]; exact div_pos (by linarith) (by linarith)
  have ht1 : 0 < 1 - t := by rw [ht, sub_pos, div_lt_one (by linarith)]; linarith
  have hne : c + w₂ ≠ c - w₂ := by intro h; linarith
  have i₁ := hΨ.2 hp hm hne ht0 ht1 (by ring)
  have i₂ := hΨ.2 hm hp hne.symm ht0 ht1 (by ring)
  have e₁ : t • (c + w₂) + (1 - t) • (c - w₂) = c + w₁ := by
    simp only [smul_eq_mul]; linear_combination htw
  have e₂ : t • (c - w₂) + (1 - t) • (c + w₂) = c - w₁ := by
    simp only [smul_eq_mul]; linear_combination -htw
  rw [e₁] at i₁
  rw [e₂] at i₂
  simp only [smul_eq_mul] at i₁ i₂
  linarith

/-! ## One compression step ((M) Lemma 7.2 (b)) -/

/-- `σ ± ρ δ♯` are values of `T_ρ S_i f`, hence lie in `[-1, 1]`. -/
theorem compress_bounds {f : (ι → Bool) → ℝ} (hf : IsBoolean f) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (i : ι) (x : ι → Bool) :
    T ρ (secS i f) x + ρ * T ρ (fun y => |secD i f y|) x ∈ Set.Icc (-1 : ℝ) 1 ∧
      T ρ (secS i f) x - ρ * T ρ (fun y => |secD i f y|) x ∈ Set.Icc (-1 : ℝ) 1 := by
  have hb : IsBounded (compress i f) := isBounded_of_isBoolean (isBoolean_compress hf i)
  have hρ : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ1⟩
  have hp := abs_le.1 (abs_T_le_one hρ hb (Function.update x i true))
  have hm := abs_le.1 (abs_T_le_one hρ hb (Function.update x i false))
  rw [T_update_true, secS_compress, secD_compress] at hp
  rw [T_update_false, secS_compress, secD_compress] at hm
  exact ⟨hp, hm⟩

/-- (M) Lemma 7.2 (b), inequality: `E Ψ(T_ρ S_i f) ≤ E Ψ(T_ρ f)` for `Ψ` concave on `[-1,1]`. -/
theorem E_T_compress_le {Ψ : ℝ → ℝ} (hΨ : ConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (i : ι) :
    E (fun x => Ψ (T ρ (compress i f) x)) ≤ E (fun x => Ψ (T ρ f x)) := by
  rw [E_comp_T_eq Ψ ρ i (compress i f), E_comp_T_eq Ψ ρ i f, secS_compress, secD_compress]
  refine E_mono fun x => ?_
  have hw : |ρ * T ρ (secD i f) x| ≤ ρ * T ρ (fun y => |secD i f y|) x := by
    rw [abs_mul, abs_of_nonneg hρ0]
    exact mul_le_mul_of_nonneg_left (abs_T_le_T_abs (by linarith) hρ1 _ x) hρ0
  obtain ⟨hp, hm⟩ := compress_bounds hf hρ0 hρ1 i x
  have := two_point_le hΨ hw hp hm
  linarith

/-- (M) Lemma 7.2 (b), strictness: if `Ψ` is strictly concave, `0 < ρ < 1` and `d_i f` takes both
values `1` and `-1`, then `E Ψ(T_ρ S_i f) < E Ψ(T_ρ f)`. -/
theorem E_T_compress_lt {Ψ : ℝ → ℝ} (hΨ : StrictConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (i : ι)
    {y₁ y₂ : ι → Bool} (hy₁ : secD i f y₁ = 1) (hy₂ : secD i f y₂ = -1) :
    E (fun x => Ψ (T ρ (compress i f) x)) < E (fun x => Ψ (T ρ f x)) := by
  rw [E_comp_T_eq Ψ ρ i (compress i f), E_comp_T_eq Ψ ρ i f, secS_compress, secD_compress]
  have hle : ∀ x, |ρ * T ρ (secD i f) x| ≤ ρ * T ρ (fun y => |secD i f y|) x := by
    intro x
    rw [abs_mul, abs_of_nonneg hρ0.le]
    exact mul_le_mul_of_nonneg_left (abs_T_le_T_abs (by linarith) hρ1.le _ x) hρ0.le
  refine E_lt_of_le_of_lt (fun x => ?_) (fun _ => true) ?_
  · obtain ⟨hp, hm⟩ := compress_bounds hf hρ0.le hρ1.le i x
    have := two_point_le hΨ.concaveOn (hle x) hp hm
    linarith
  · have hw : |ρ * T ρ (secD i f) (fun _ => true)| <
        ρ * T ρ (fun y => |secD i f y|) (fun _ => true) := by
      rw [abs_mul, abs_of_nonneg hρ0.le]
      exact mul_lt_mul_of_pos_left (abs_T_lt_T_abs (by linarith) hρ1 hy₁ hy₂ _) hρ0
    obtain ⟨hp, hm⟩ := compress_bounds hf hρ0.le hρ1.le i (fun _ => true)
    have := two_point_lt hΨ hw hp hm
    linarith

/-- (M) Lemma 7.2 (c), second part: reflections do not change `E Ψ(T_ρ f)`. -/
theorem E_T_comp_reflectMask (Ψ : ℝ → ℝ) (ρ : ℝ) (m : ι → Bool) (f : (ι → Bool) → ℝ) :
    E (fun x => Ψ (T ρ (fun y => f (reflectMask m y)) x)) = E (fun x => Ψ (T ρ f x)) := by
  simp only [T_comp_reflectMask]
  exact E_comp_reflectMask m (fun x => Ψ (T ρ f x))

/-! ## Iterated compression: inequality and equality case -/

theorem E_T_compressList_le {Ψ : ℝ → ℝ} (hΨ : ConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (l : List ι) :
    E (fun x => Ψ (T ρ (compressList l f) x)) ≤ E (fun x => Ψ (T ρ f x)) := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [compressList_cons]
    exact (E_T_compress_le hΨ (isBoolean_compressList hf l) hρ0 hρ1 i).trans ih

theorem eq_reflect_of_E_T_compressList_eq {Ψ : ℝ → ℝ}
    (hΨ : StrictConcaveOn ℝ (Set.Icc (-1) 1) Ψ) {f : (ι → Bool) → ℝ} (hf : IsBoolean f)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (l : List ι)
    (heq : E (fun x => Ψ (T ρ (compressList l f) x)) = E (fun x => Ψ (T ρ f x))) :
    ∃ m : ι → Bool, ∀ x, compressList l f x = f (reflectMask m x) := by
  induction l with
  | nil => exact ⟨fun _ => false, fun x => by rw [compressList_nil, reflectMask_false]⟩
  | cons i l ih =>
    rw [compressList_cons] at heq ⊢
    have hgB : IsBoolean (compressList l f) := isBoolean_compressList hf l
    have h1 := E_T_compress_le hΨ.concaveOn hgB hρ0.le hρ1.le i
    have h2 := E_T_compressList_le hΨ.concaveOn hf hρ0.le hρ1.le l
    have hg_eq : E (fun x => Ψ (T ρ (compressList l f) x)) = E (fun x => Ψ (T ρ f x)) :=
      le_antisymm h2 (by rw [← heq]; exact h1)
    obtain ⟨m, hm⟩ := ih hg_eq
    have hstep : E (fun x => Ψ (T ρ (compress i (compressList l f)) x)) =
        E (fun x => Ψ (T ρ (compressList l f) x)) := by rw [heq, hg_eq]
    have hnot : ¬ ((∃ y, secD i (compressList l f) y = 1) ∧
        (∃ y, secD i (compressList l f) y = -1)) := by
      rintro ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
      exact (E_T_compress_lt hΨ hgB hρ0 hρ1 i hy₁ hy₂).ne hstep
    rcases compress_eq_or hgB i hnot with hc | hc
    · exact ⟨m, fun x => by rw [hc, hm]⟩
    · refine ⟨fun j => xor (unitMask i j) (m j), fun x => ?_⟩
      rw [hc, hm]
      change f (reflectMask m (reflectMask (unitMask i) x)) = _
      rw [reflectMask_comp]

/-- (M) Lemma 7.2 for a general concave `Ψ` on `[-1, 1]`. -/
theorem compression_general {Ψ : ℝ → ℝ} (hΨ : ConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ g : (ι → Bool) → ℝ, IsBoolean g ∧ Monotone g ∧ E g = E f ∧
      E (fun x => Ψ (T ρ g x)) ≤ E (fun x => Ψ (T ρ f x)) ∧
      (StrictConcaveOn ℝ (Set.Icc (-1) 1) Ψ → 0 < ρ → ρ < 1 →
        E (fun x => Ψ (T ρ g x)) = E (fun x => Ψ (T ρ f x)) →
        ∃ m : ι → Bool, ∀ x, g x = f (reflectMask m x)) :=
  ⟨compressList (Finset.univ : Finset ι).toList f, isBoolean_compressList hf _,
    monotone_of_monoIn fun j =>
      monoIn_compressList f _ j (Finset.mem_toList.2 (Finset.mem_univ j)),
    E_compressList f _, E_T_compressList_le hΨ hf hρ0 hρ1 _,
    fun hs h0 h1 heq => eq_reflect_of_E_T_compressList_eq hs hf h0 h1 _ heq⟩

end Compression

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- (M) Lemma 7.2, consequence: for Boolean `f` and `0 ≤ ρ ≤ 1` there is a monotone Boolean `g` with
the same
mean and `E D(T_ρ g) ≤ E D(T_ρ f)`; if moreover `0 < ρ < 1` and equality holds, then `g = f ∘ R` for
a
composition `R` of coordinate reflections. -/
theorem compression_main {f : (ι → Bool) → ℝ} (hf : IsBoolean f) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤
  1) :
    ∃ g : (ι → Bool) → ℝ, IsBoolean g ∧ Monotone g ∧ E g = E f ∧
      E (fun x => Spec.D (T ρ g x)) ≤ E (fun x => Spec.D (T ρ f x)) ∧
      (0 < ρ → ρ < 1 → E (fun x => Spec.D (T ρ g x)) = E (fun x => Spec.D (T ρ f x)) →
        ∃ m : ι → Bool, ∀ x, g x = f (reflectMask m x)) := by
  obtain ⟨g, hgB, hgM, hgE, hgle, hgeq⟩ :=
    Compression.compression_general D_strictConcaveOn.concaveOn hf hρ0 hρ1
  exact ⟨g, hgB, hgM, hgE, hgle, fun h0 h1 heq => hgeq D_strictConcaveOn h0 h1 heq⟩

end QStab

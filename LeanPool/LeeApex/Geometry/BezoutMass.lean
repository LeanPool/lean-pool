/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Geometry.BezoutDim

/-! Dimension estimates for filtered coordinate rings and their normalized Hilbert series. -/

@[expose] public section

namespace Thresholds.Bezout
open MvPolynomial

/-- Store the difference between the degree bound and the actual degree at `none`. -/
private def addSlack (σ : Type*) [Fintype σ] (t : ℕ) :
    {f : σ → ℕ // ∑ i, f i ≤ t} ≃ {g : Option σ → ℕ // ∑ i, g i = t} where
  toFun f := ⟨fun i => i.elim (t - ∑ j, f.val j) f.val, by
    rw [Fintype.sum_option]
    exact Nat.sub_add_cancel f.property⟩
  invFun g := ⟨fun i => g.val (some i), by
    have h := g.property
    rw [Fintype.sum_option] at h
    exact (Nat.le_add_left _ _).trans h.le⟩
  left_inv _ := rfl
  right_inv g := by
    apply Subtype.ext
    funext i
    cases i with
    | some j => rfl
    | none =>
      have h := g.property
      rw [Fintype.sum_option] at h
      change t - (∑ i, g.val (some i)) = g.val none
      exact (Nat.sub_eq_iff_eq_add ((Nat.le_add_left _ _).trans h.le)).mpr h.symm

/-- Monomials of degree at most `t` correspond to multisets of size `t`
on the variables and one additional symbol. -/
theorem count_piece (K σ : Type*) [Field K] [Fintype σ] (t : ℕ) :
    Module.finrank K (restrictTotalDegree σ K t) =
      (t + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  let S := {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ t}
  let e : S ≃ {f : σ → ℕ // ∑ i, f i ≤ t} :=
    Finsupp.equivFunOnFinite.subtypeEquiv (by simp [S, Finsupp.sum_fintype])
  let indices := e.trans ((addSlack σ t).trans (Sym.equivNatSumOfFintype (Option σ) t).symm)
  rw [restrictTotalDegree,
    Module.finrank_eq_card_basis ((basisRestrictSupport K S).reindex indices),
    Sym.card_sym_eq_choose, Fintype.card_option, Nat.add_comm (Fintype.card σ + 1),
    ← Nat.add_assoc, Nat.add_sub_cancel, Nat.choose_symm_add]

end Thresholds.Bezout

/-! Dimension inequalities for the degree filtration of an affine coordinate ring. -/

namespace Thresholds.Bezout

open Module MvPolynomial LinearMap

variable {K σ : Type*} [Field K] {I J p : Ideal (MvPolynomial σ K)}

/-- Projection from the quotient by I maps the filtered piece onto the
piece of the same degree in the quotient by J. -/
private theorem piece_projection (h : I ≤ J) (t : ℕ) :
    ((Ideal.Quotient.factorₐ K h).toLinearMap.domRestrict (piece I t)).range = piece J t := by
  rw [range_domRestrict, piece, piece, ← Submodule.map_comp]
  rfl

variable [Finite σ]

instance piece_finiteDimensional (I : Ideal (MvPolynomial σ K)) (t : ℕ) :
    FiniteDimensional K (piece I t) := by
  unfold piece
  infer_instance

theorem rank_le (I : Ideal (MvPolynomial σ K)) (t : ℕ) :
    H I t ≤ finrank K (restrictTotalDegree σ K t) :=
  Submodule.finrank_map_le (Ideal.Quotient.mkₐ K I).toLinearMap _

theorem rank_mono (I : Ideal (MvPolynomial σ K)) : Monotone (H I) := by
  intro s t hst
  apply Submodule.finrank_mono
  apply Submodule.map_mono
  intro f hf
  exact (mem_restrictTotalDegree σ t f).mpr (((mem_restrictTotalDegree σ s f).mp hf).trans hst)

theorem rank_anti (h : I ≤ J) (t : ℕ) : H J t ≤ H I t := by
  unfold H
  rw [← piece_projection h t]
  exact finrank_range_le _

/-- Multiples of b in degree at most t + d die modulo J. Their dimension
modulo I is at least the dimension in degree t modulo p, by the kernel hypothesis. -/
theorem rank_step {b : MvPolynomial σ K} {d : ℕ} (hIJ : I ≤ J) (hb : b ∈ J)
    (hd : b.totalDegree ≤ d) (hker : ∀ f, b * f ∈ I → f ∈ p) (t : ℕ) :
    H J (t + d) + H p t ≤ H I (t + d) := by
  let π := (Ideal.Quotient.factorₐ K hIJ).toLinearMap.domRestrict (piece I (t + d))
  let T : restrictTotalDegree σ K t →ₗ[K] piece I (t + d) :=
    ((Ideal.Quotient.mkₐ K I).toLinearMap.comp (LinearMap.mulLeft K b)).restrict (by
      intro f hf
      refine ⟨b * f, (mem_restrictTotalDegree σ _ _).mpr ?_, rfl⟩
      have ht := (mem_restrictTotalDegree σ t f).mp hf
      exact (totalDegree_mul b f).trans ((Nat.add_le_add hd ht).trans_eq (Nat.add_comm d t)))
  let P := (Ideal.Quotient.mkₐ K p).toLinearMap.domRestrict (restrictTotalDegree σ K t)
  have hr : range T ≤ ker π := by
    rintro _ ⟨f, rfl⟩
    change Ideal.Quotient.mk J (b * f.val) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (J.mul_mem_right _ hb)
  have hk : ker T ≤ ker P := by
    intro f hf
    have hz : Ideal.Quotient.mk I (b * f.val) = 0 := congrArg Subtype.val (mem_ker.mp hf)
    change Ideal.Quotient.mk p f.val = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker _ (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  have hπ := π.finrank_range_add_finrank_ker
  have hP := P.finrank_range_add_finrank_ker
  have hT := T.finrank_range_add_finrank_ker
  have h₁ := Submodule.finrank_mono hr
  have h₂ := Submodule.finrank_mono hk
  rw [show range π = piece J (t + d) from piece_projection hIJ _] at hπ
  rw [show range P = piece p t from range_domRestrict _ _] at hP
  unfold H
  omega

end Thresholds.Bezout

namespace Thresholds.Bezout
open MvPolynomial

variable {K σ : Type*} [Field K] [Finite σ] {s : Ideal (MvPolynomial σ K)}
  {n : ℕ} {c : Fin n → σ}

/-- Independent coordinates embed all polynomials of degree at most `t` in those
coordinates into the degree-`t` piece of the coordinate ring. -/
theorem lower_piece
    (hc : AlgebraicIndependent K (fun i => Ideal.Quotient.mk s (X (c i)))) (t : ℕ) :
    (t + n).choose n ≤ H s t := by
  let E := (Ideal.Quotient.mkₐ K s).comp (rename c)
  have hi : Function.Injective E := by
    have he : E = aeval (fun i => Ideal.Quotient.mk s (X (c i))) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [aeval_X]
      change Ideal.Quotient.mk s (rename c (X i)) = _
      rw [rename_X]
    rw [he]
    exact algebraicIndependent_iff_injective_aeval.mp hc
  let F : restrictTotalDegree (Fin n) K t →ₗ[K] piece s t :=
    E.toLinearMap.restrict (by
      intro p hp
      refine ⟨rename c p, (mem_restrictTotalDegree σ t _).mpr ?_, rfl⟩
      exact (totalDegree_rename_le c p).trans ((mem_restrictTotalDegree _ _ _).mp hp))
  have hf : Function.Injective F := by
    intro p q hpq
    exact Subtype.ext (hi (congrArg Subtype.val hpq))
  have h := LinearMap.finrank_le_finrank_of_injective hf
  rw [count_piece, Fintype.card_fin] at h
  exact h

end Thresholds.Bezout

/-! Generating series for the dimensions of filtered coordinate rings. -/

noncomputable section
namespace Thresholds.Bezout

/-- Generating function of a sequence of filtered dimensions. -/
def series (f : ℕ → ℕ) (x : ℝ) : ℝ := ∑' t, (f t : ℝ) * x ^ t

/-- A polynomial-growth bound of the binomial form used for the generating function. -/
def bounded (f : ℕ → ℕ) : Prop := ∃ n : ℕ, ∀ t, f t ≤ (t + n).choose n

variable {f g h : ℕ → ℕ} {x : ℝ} {d n : ℕ}

theorem series_nonneg (f : ℕ → ℕ) (hx : 0 < x) : 0 ≤ series f x :=
  tsum_nonneg fun t => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.le t)

private theorem term_le {a b : ℕ} (hx : 0 < x) (t : ℕ) (h : a ≤ b) :
    (a : ℝ) * x ^ t ≤ (b : ℝ) * x ^ t :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) (pow_nonneg hx.le t)

private theorem choose_sum (hx : 0 < x) (hx1 : x < 1) (n : ℕ) :
    HasSum (fun t : ℕ => ((t + n).choose n : ℝ) * x ^ t) (1 / (1 - x) ^ (n + 1)) :=
  hasSum_choose_mul_geometric_of_norm_lt_one n (by rwa [Real.norm_eq_abs, abs_of_pos hx])

private theorem series_sum (hx : 0 < x) (hx1 : x < 1) (hf : bounded f) :
    HasSum (fun t => (f t : ℝ) * x ^ t) (series f x) := by
  obtain ⟨n, hn⟩ := hf
  exact (Summable.of_nonneg_of_le (fun t => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.le t))
    (fun t => term_le hx t (hn t)) (choose_sum hx hx1 n).summable).hasSum

/-- Multiplication by x ^ d inserts d zero coefficients. -/
private theorem series_shift (d : ℕ) (hf : HasSum (fun t => (f t : ℝ) * x ^ t) (series f x)) :
    HasSum (fun t => if d ≤ t then (f (t - d) : ℝ) * x ^ t else 0) (x ^ d * series f x) := by
  rw [← hasSum_nat_add_iff' d, Finset.sum_eq_zero, sub_zero]
  · convert! hf.mul_left (x ^ d) using 1
    funext t
    rw [ite_eq_left (Nat.le_add_left d t), Nat.add_sub_cancel, pow_add]
    ring
  · intro t ht
    exact ite_eq_right (not_le.mpr (Finset.mem_range.mp ht))

/-- Count two families that fit together after a degree shift. -/
theorem series_split (hx : 0 < x) (hx1 : x < 1) (hf : bounded f) (hg : bounded g)
    (hh : bounded h) (hs : ∀ t, g t + h t ≤ f (t + d)) :
    x ^ d * (series g x + series h x) ≤ series f x := by
  rw [mul_add]
  refine hasSum_le ?_ ((series_shift d (series_sum hx hx1 hg)).add
    (series_shift d (series_sum hx hx1 hh))) (series_sum hx hx1 hf)
  intro t
  by_cases ht : d ≤ t
  · rw [ite_eq_left ht, ite_eq_left ht, ← add_mul, ← Nat.cast_add]
    exact term_le hx t (by simpa only [Nat.sub_add_cancel ht] using hs (t - d))
  · rw [ite_eq_right ht, ite_eq_right ht, zero_add]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.le _)

/-- Bound the cost of one cut by the degree times 1 − x. The unshifted
inequality controls the initial coefficients with t < d. -/
theorem series_cut (hx : 0 < x) (hx1 : x < 1) (hf : bounded f) (hg : bounded g)
    (hgf : ∀ t, g t ≤ f t) (hs : ∀ t, g (t + d) + f t ≤ f (t + d)) :
    series g x ≤ (d : ℝ) * (1 - x) * series f x := by
  have hsum := series_sum hx hx1 hf
  have hcut : series g x + x ^ d * series f x ≤ series f x := by
    refine hasSum_le ?_ ((series_sum hx hx1 hg).add (series_shift d hsum)) hsum
    intro t
    by_cases ht : d ≤ t
    · rw [ite_eq_left ht, ← add_mul, ← Nat.cast_add]
      exact term_le hx t (by simpa only [Nat.sub_add_cancel ht] using hs (t - d))
    · rw [ite_eq_right ht, add_zero]
      exact term_le hx t (hgf t)
  have hb : 1 - x ^ d ≤ (d : ℝ) * (1 - x) := by
    linarith only [one_add_mul_sub_le_pow (by linarith : -1 ≤ x) d]
  exact le_trans (by linarith only [hcut]) (mul_le_mul_of_nonneg_right hb (series_nonneg f hx))

theorem series_lower (hx : 0 < x) (hx1 : x < 1) (hf : bounded f)
    (hl : ∀ t, (t + n).choose n ≤ f t) :
    1 ≤ (1 - x) ^ (n + 1) * series f x := by
  rw [mul_comm, ← div_le_iff₀ (pow_pos (sub_pos.mpr hx1) (n + 1))]
  exact hasSum_le (fun t => term_le hx t (hl t)) (choose_sum hx hx1 n) (series_sum hx hx1 hf)

theorem series_upper (hx : 0 < x) (hx1 : x < 1)
    (hu : ∀ t, f t ≤ (t + n).choose n) :
    (1 - x) ^ (n + 1) * series f x ≤ 1 := by
  rw [mul_comm, ← le_div_iff₀ (pow_pos (sub_pos.mpr hx1) (n + 1))]
  exact hasSum_le (fun t => term_le hx t (hu t)) (series_sum hx hx1 ⟨n, hu⟩) (choose_sum hx hx1 n)

end Thresholds.Bezout
end

/-! A normalized Hilbert series. A cut costs at most d(1 - x), while
a component of codimension at most a contributes at least (1 - x) ^ a. -/

noncomputable section
namespace Thresholds.Bezout
open MvPolynomial

variable {K σ : Type*} [Field K] [Fintype σ] {I J s : Ideal (MvPolynomial σ K)}
    {S : Finset (Ideal (MvPolynomial σ K))} {x : ℝ}

/-- The normalized Hilbert series of the filtered coordinate ring. -/
def mass (I : Ideal (MvPolynomial σ K)) (x : ℝ) : ℝ :=
  (1 - x) ^ (Fintype.card σ + 1) * series (H I) x

theorem mass_nonneg (I : Ideal (MvPolynomial σ K)) (hx : 0 < x) (h1 : x < 1) :
    0 ≤ mass I x :=
  mul_nonneg (pow_nonneg (sub_nonneg.mpr h1.le) _) (series_nonneg _ hx)

theorem H_le (I : Ideal (MvPolynomial σ K)) (t : ℕ) :
    H I t ≤ (t + Fintype.card σ).choose (Fintype.card σ) :=
  (rank_le I t).trans_eq (count_piece K σ t)

omit [Fintype σ] in
theorem H_bounded [Finite σ] (I : Ideal (MvPolynomial σ K)) : bounded (H I) := by
  let _ := Fintype.ofFinite σ
  exact ⟨Fintype.card σ, H_le I⟩

theorem mass_le (I : Ideal (MvPolynomial σ K)) (hx : 0 < x) (h1 : x < 1) :
    mass I x ≤ 1 :=
  series_upper hx h1 (H_le I)

theorem mass_min [IsAlgClosed K] {a : ℕ} (hg : generated I a)
    (hs : s ∈ I.minimalPrimes) (hx : 0 < x) (h1 : x < 1) :
    (1 - x) ^ a ≤ mass s x := by
  obtain ⟨c, hc⟩ := min_coords hg hs
  have h := series_lower hx h1 (H_bounded _) (lower_piece hc)
  have hn := sub_nonneg.mpr h1.le
  let n := Fintype.card σ
  calc
    (1 - x) ^ a ≤ (1 - x) ^ (n - (n - a)) :=
      pow_le_pow_of_le_one hn (sub_le_self _ hx.le) (by omega)
    _ ≤ (1 - x) ^ (n - (n - a)) * ((1 - x) ^ (n - a + 1) * series (H s) x) :=
      le_mul_of_one_le_right (pow_nonneg hn _) h
    _ = mass s x := by
      rw [← mul_assoc, ← pow_add, show n - (n - a) + (n - a + 1) = n + 1 by omega]
      rfl

theorem mass_erase [DecidableEq (Ideal (MvPolynomial σ K))]
    (hS : (S : Set _) ⊆ J.minimalPrimes) (hs : s ∈ S) (h : s ∈ I.minimalPrimes) :
    ∃ e : ℕ, ∀ x : ℝ, 0 < x → x < 1 →
      x ^ e * (mass (core I (S.erase s)) x + mass s x) ≤ mass (core I S) x := by
  obtain ⟨hrest, hle, b, hb, hbs⟩ := separator hS hs h
  refine ⟨b.totalDegree, fun x hx h1 => ?_⟩
  have hker (f : MvPolynomial σ K) (hf : b * f ∈ core I S) : f ∈ s :=
    (h.1.1.mem_or_mem (hle hf)).resolve_left hbs
  have hi := series_split (d := b.totalDegree) hx h1 (H_bounded _) (H_bounded _)
    (H_bounded _) fun t => (add_le_add
      (rank_mono _ (Nat.le_add_right t b.totalDegree)) le_rfl).trans
        (rank_step hrest hb le_rfl hker t)
  unfold mass
  rw [← mul_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi (pow_nonneg (sub_nonneg.mpr h1.le) _)

theorem mass_cut {g : MvPolynomial σ K} {d : ℕ} (hd : g.totalDegree ≤ d)
    (hav : ∀ p ∈ relevant I S, g ∉ p) (hx : 0 < x) (h1 : x < 1) :
    mass (core (I ⊔ Ideal.span {g}) S) x ≤ (d : ℝ) * (1 - x) * mass (core I S) x := by
  have hreg := core_regular hav
  have hin : core I S ≤ core (I ⊔ Ideal.span {g}) S := core_mono le_sup_left S
  have hg : g ∈ core (I ⊔ Ideal.span {g}) S :=
    le_core _ S (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton g)))
  have hm := series_cut hx h1 (H_bounded _) (H_bounded _) (rank_anti hin)
    (rank_step hin hg hd hreg)
  unfold mass
  rw [mul_left_comm ((d : ℝ) * (1 - x))]
  exact mul_le_mul_of_nonneg_left hm (pow_nonneg (sub_nonneg.mpr h1.le) _)

end Thresholds.Bezout
end

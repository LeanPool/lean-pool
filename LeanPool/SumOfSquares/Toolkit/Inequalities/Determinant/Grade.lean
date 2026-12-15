/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Inequalities.Determinant.Norm

/-!
# The product of two blades with common vectors

Let `U` (`r` vectors), `P` (`p` vectors), and `Q` (`q` vectors) be families in `R^κ`, and let
`α = U ∧ P`, `β = U ∧ Q` be the blades of `U` followed by `P`, and of `U` followed by `Q`.

* `SoS.Clifford.mul_blade_append_eq_zero`: the Clifford product `α β` has no component of grade
  above `p + q`;
* `SoS.Clifford.sum_sq_mul_blade_append`: its component of grade `p + q` has squared norm
  `D(U) D(U, P, Q)`, for the Gram determinants `D`.

**Proof.** By induction on `r`. For `r = 0`, the top component of `α β` is `α ∧ β`, the blade of
`P` followed by `Q`, whose squared norm is its Gram determinant. For `r > 0`, first for the
universal vectors over `ℤ` (an integral domain), let `u` be the first vector of `U`, `λ = ‖u‖²`,
and replace every other vector `v` by `λ v - (u · v) u`, orthogonal to `u`; with `α'`, `β'` the
blades of the replaced families without `u`, `λ^{s-1} α = u α'` and `λ^{t-1} β = u β'`, so
`λ^{s+t-2} α β = (-1)^{s-1} λ α' β'`, with `s = r + p`, `t = r + q`. The replaced families have
`r - 1` common vectors and the same `p + q`; the Gram determinants scale by
`λ D(b) = λ^{2k} D(u, v)`; `λ ≠ 0` cancels; ring homomorphisms give every family.
-/

@[expose] public section

namespace SoS

open Finset

namespace Clifford

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {R : Type*} [CommRing R]

namespace Grade

/-! ### Grades of products -/

omit [Fintype κ] in
private lemma card_le_card_add_card_symmDiff (I L : Finset κ) :
    L.card ≤ I.card + (symmDiff I L).card := by
  calc L.card ≤ (I ∪ symmDiff I L).card := by
        refine card_le_card fun x hx ↦ ?_
        by_cases hI : x ∈ I
        · exact mem_union_left _ hI
        · exact mem_union_right _ (mem_symmDiff.2 (Or.inr ⟨hx, hI⟩))
    _ ≤ I.card + (symmDiff I L).card := card_union_le _ _

/-- If `x` vanishes above grade `a` and `y` above grade `b`, then `x y` vanishes above `a + b`. -/
private lemma mul_apply_eq_zero_of_lt {x y : Finset κ → R} {a b : ℕ}
    (hx : ∀ I : Finset κ, a < I.card → x I = 0) (hy : ∀ J : Finset κ, b < J.card → y J = 0)
    {L : Finset κ} (hL : a + b < L.card) : mul x y L = 0 := by
  refine sum_eq_zero fun I _ ↦ ?_
  by_cases hI : a < I.card
  · rw [hx I hI, mul_zero, zero_mul]
  · rw [hy _ (by have := card_le_card_add_card_symmDiff I L; omega), mul_zero]

/-- The components of `x y` of grade at least `a + b` only depend on the components of `x` of
grade at least `a`, if `y` vanishes above grade `b`. -/
private lemma mul_apply_congr_left {x x' y : Finset κ → R} {a b : ℕ}
    (hx : ∀ I : Finset κ, a ≤ I.card → x I = x' I) (hy : ∀ J : Finset κ, b < J.card → y J = 0)
    {L : Finset κ} (hL : a + b ≤ L.card) : mul x y L = mul x' y L := by
  refine sum_congr rfl fun I _ ↦ ?_
  by_cases hI : a ≤ I.card
  · rw [hx I hI]
  · rw [hy _ (by have := card_le_card_add_card_symmDiff I L; omega), mul_zero, mul_zero]

/-- The components of `x y` of grade at least `a + b` only depend on the components of `y` of
grade at least `b`, if `x` vanishes above grade `a`. -/
private lemma mul_apply_congr_right {x y y' : Finset κ → R} {a b : ℕ}
    (hx : ∀ I : Finset κ, a < I.card → x I = 0) (hy : ∀ J : Finset κ, b ≤ J.card → y J = y' J)
    {L : Finset κ} (hL : a + b ≤ L.card) : mul x y L = mul x y' L := by
  refine sum_congr rfl fun I _ ↦ ?_
  by_cases hI : a < I.card
  · rw [hx I hI, mul_zero, zero_mul, zero_mul]
  · rw [hy _ (by have := card_le_card_add_card_symmDiff I L; omega)]

private lemma vec_apply_of_card_ne (u : κ → R) {I : Finset κ} (hI : I.card ≠ 1) : vec u I = 0 :=
  sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hI (by rw [h, card_singleton])

/-! ### Reindexing -/

omit [Fintype κ] in
private lemma blade_comp_cast {k k' : ℕ} (v : Fin k → κ → R) (h : k' = k) :
    blade (v ∘ Fin.cast h) = blade v := by
  subst h
  rfl

omit [LinearOrder κ] in
private lemma gramDet_comp_cast {k k' : ℕ} (v : Fin k → κ → R) (h : k' = k) :
    gramDet (v ∘ Fin.cast h) = gramDet v := by
  subst h
  rfl

omit [Fintype κ] [LinearOrder κ] in
private lemma apply_append_ringHom {S : Type*} [CommRing S] (f : R →+* S) {m n : ℕ}
    (v : Fin m → κ → R) (w : Fin n → κ → R) :
    (fun a j ↦ f (Fin.append v w a j)) =
      Fin.append (fun a j ↦ f (v a j)) (fun a j ↦ f (w a j)) := by
  funext a
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) a <;> simp

/-! ### The case without common vectors -/

/-- The component of grade `p + q` of `(P₀ ∧ ⋯) (Q₀ ∧ ⋯)` is `P₀ ∧ ⋯ ∧ Q₀ ∧ ⋯`. -/
private theorem mul_blade_apply_of_card {p q : ℕ} (P : Fin p → κ → R) (Q : Fin q → κ → R)
    {L : Finset κ} (hL : L.card = p + q) :
    mul (blade P) (blade Q) L = blade (Fin.append P Q) L := by
  induction p generalizing L with
  | zero => rw [blade_fin_zero, Clifford.one_mul, Fin.append_left_nil P Q rfl, blade_comp_cast]
  | succ p ih =>
    obtain ⟨u, P, rfl⟩ : ∃ u P', P = Fin.cons u P' :=
      ⟨P 0, Fin.tail P, (Fin.cons_self_tail P).symm⟩
    have hQ : ∀ J : Finset κ, q < J.card → blade Q J = 0 :=
      fun J hJ ↦ blade_apply_of_card_ne Q hJ.ne'
    have hu : ∀ I : Finset κ, 1 < I.card → vec u I = 0 :=
      fun I hI ↦ vec_apply_of_card_ne u hI.ne'
    have hP : ∀ I : Finset κ, p + 1 ≤ I.card →
        blade (Fin.cons u P) I = mul (vec u) (blade P) I := by
      intro I hI
      rcases hI.eq_or_lt with h | h
      · exact (mul_vec_blade_apply_of_card u P h.symm).symm
      · rw [blade_apply_of_card_ne _ h.ne', mul_apply_eq_zero_of_lt (a := 1) (b := p) hu
          (fun J hJ ↦ blade_apply_of_card_ne P hJ.ne') (by omega)]
    have hPQ : ∀ J : Finset κ, p + q ≤ J.card →
        mul (blade P) (blade Q) J = blade (Fin.append P Q) J := by
      intro J hJ
      rcases hJ.eq_or_lt with h | h
      · exact ih P h.symm
      · rw [mul_apply_eq_zero_of_lt (fun I hI ↦ blade_apply_of_card_ne P hI.ne') hQ h,
          blade_apply_of_card_ne _ h.ne']
    rw [mul_apply_congr_left hP hQ hL.ge, Clifford.mul_assoc,
      mul_apply_congr_right hu hPQ (by omega),
      mul_vec_blade_apply_of_card u _ (by omega), Fin.append_cons, blade_comp_cast]

/-! ### The induction on the number of common vectors -/

/-- The two conclusions for the blades `U ∧ P` and `U ∧ Q`. -/
private abbrev Holds {S : Type*} [CommRing S] {r p q : ℕ} (U : Fin r → κ → S)
    (P : Fin p → κ → S) (Q : Fin q → κ → S) : Prop :=
  (∀ L : Finset κ, p + q < L.card →
      mul (blade (Fin.append U P)) (blade (Fin.append U Q)) L = 0) ∧
    ∑ L with L.card = p + q, mul (blade (Fin.append U P)) (blade (Fin.append U Q)) L ^ 2 =
      gramDet U * gramDet (Fin.append U (Fin.append P Q))

private theorem holds_zero {p q : ℕ} (U : Fin 0 → κ → R) (P : Fin p → κ → R)
    (Q : Fin q → κ → R) : Holds U P Q := by
  unfold Holds
  rw [Fin.append_left_nil U P rfl, Fin.append_left_nil U Q rfl,
    Fin.append_left_nil U _ rfl, blade_comp_cast, blade_comp_cast, gramDet_comp_cast,
    show gramDet U = 1 from Matrix.det_isEmpty, one_mul]
  refine ⟨fun L hL ↦ mul_apply_eq_zero_of_lt (fun I hI ↦ blade_apply_of_card_ne P hI.ne')
    (fun J hJ ↦ blade_apply_of_card_ne Q hJ.ne') hL, ?_⟩
  rw [sum_congr rfl fun L hL ↦ by rw [mul_blade_apply_of_card P Q (mem_filter.1 hL).2],
    sum_filter_of_ne fun L _ h ↦ ?_, ← normSq_blade]
  · rfl
  · by_contra hL
    exact h (by rw [blade_apply_of_card_ne _ hL, zero_pow two_ne_zero])

/-- Without coordinates, both sides vanish. -/
private theorem holds_of_isEmpty [IsEmpty κ] {r p q : ℕ} (U : Fin (r + 1) → κ → R)
    (P : Fin p → κ → R) (Q : Fin q → κ → R) : Holds U P Q := by
  have hb : ∀ I : Finset κ, blade (Fin.append U P) I = 0 := fun I ↦
    blade_apply_of_card_ne _ (by rw [Finset.eq_empty_of_isEmpty I, card_empty]; omega)
  have hm : ∀ L : Finset κ, mul (blade (Fin.append U P)) (blade (Fin.append U Q)) L = 0 :=
    fun L ↦ sum_eq_zero fun I _ ↦ by rw [hb, mul_zero, zero_mul]
  refine ⟨fun L _ ↦ hm L, ?_⟩
  rw [sum_congr rfl fun L _ ↦ by rw [hm, zero_pow two_ne_zero], sum_const_zero,
    show gramDet U = 0 from Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ by simp, zero_mul]

/-- `bₐ = ‖u‖² vₐ - (u · vₐ) u`, orthogonal to `u`. -/
private noncomputable def orth {k : ℕ} (u : κ → R) (v : Fin k → κ → R) : Fin k → κ → R :=
  fun a j ↦ (∑ i, u i ^ 2) * v a j - (∑ i, u i * v a i) * u j

omit [LinearOrder κ] in
private lemma orth_append (u : κ → R) {m n : ℕ} (v : Fin m → κ → R) (w : Fin n → κ → R) :
    orth u (Fin.append v w) = Fin.append (orth u v) (orth u w) := by
  funext a j
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) a <;> simp [orth]

omit [LinearOrder κ] in
private lemma sum_mul_orth (u : κ → R) {k : ℕ} (v : Fin k → κ → R) (a : Fin k) :
    ∑ j, u j * orth u v a j = 0 := by
  have h₁ : ∑ j, u j * ((∑ i, u i ^ 2) * v a j) = (∑ i, u i ^ 2) * ∑ j, u j * v a j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  have h₂ : ∑ j, u j * ((∑ i, u i * v a i) * u j) = (∑ i, u i * v a i) * ∑ j, u j ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  simp only [orth, mul_sub, sum_sub_distrib, h₁, h₂]
  ring

private lemma blade_cons_orth' (u : κ → R) {k : ℕ} (v : Fin k → κ → R) :
    blade (Fin.cons u (orth u v) : Fin (k + 1) → κ → R) =
      (∑ i, u i ^ 2) ^ k • blade (Fin.cons u v : Fin (k + 1) → κ → R) :=
  blade_cons_orth u v

omit [LinearOrder κ] in
private lemma gramDet_orth' (u : κ → R) {k : ℕ} (v : Fin k → κ → R) :
    (∑ i, u i ^ 2) * gramDet (orth u v) =
      (∑ i, u i ^ 2) ^ (2 * k) * gramDet (Fin.cons u v : Fin (k + 1) → κ → R) :=
  gramDet_orth u v

/-- `λ^{k+m} (u ∧ v ∧ w) = u (b(v) ∧ b(w))`. -/
private lemma smul_blade_append_cons (u : κ → R) {k m : ℕ} (v : Fin k → κ → R)
    (w : Fin m → κ → R) :
    (∑ i, u i ^ 2) ^ (k + m) • blade (Fin.append (Fin.cons u v) w) =
      mul (vec u) (blade (Fin.append (orth u v) (orth u w))) := by
  rw [Fin.append_cons, blade_comp_cast, ← blade_cons_orth', ← orth_append,
    mul_vec_blade (sum_mul_orth u _)]

/-- `(u α) (u β) = (-1)^s ‖u‖² α β` if `α u = (-1)^s u α`. -/
private lemma mul_vec_mul_mul_vec {u : κ → R} {α β : Finset κ → R} {s : ℕ}
    (hα : mul α (vec u) = ((-1) ^ s : R) • mul (vec u) α) :
    mul (mul (vec u) α) (mul (vec u) β) = ((-1) ^ s * ∑ i, u i ^ 2) • mul α β := by
  rw [Clifford.mul_assoc, ← Clifford.mul_assoc α, hα, Clifford.smul_mul, Clifford.mul_smul,
    Clifford.mul_assoc (vec u) α β, ← Clifford.mul_assoc (vec u) (vec u), mul_vec_self,
    Clifford.smul_mul, Clifford.one_mul, smul_smul]

/-- Equation (36): for `s = r + p`, `t = r + q`, with `α'`, `β'` the blades of the replaced
vectors of `U, P` and of `U, Q`, `λ^{s+t} (u ∧ U ∧ P) (u ∧ U ∧ Q) = (-1)^s λ α' β'`. -/
private lemma pow_smul_mul_blade_append (u : κ → R) {r p q : ℕ} (U : Fin r → κ → R)
    (P : Fin p → κ → R) (Q : Fin q → κ → R) :
    (∑ i, u i ^ 2) ^ (r + p + (r + q)) •
        mul (blade (Fin.append (Fin.cons u U) P)) (blade (Fin.append (Fin.cons u U) Q)) =
      ((-1) ^ (r + p) * ∑ i, u i ^ 2) •
        mul (blade (Fin.append (orth u U) (orth u P)))
          (blade (Fin.append (orth u U) (orth u Q))) := by
  have hα : mul (blade (Fin.append (orth u U) (orth u P))) (vec u) =
      ((-1) ^ (r + p) : R) • mul (vec u) (blade (Fin.append (orth u U) (orth u P))) :=
    mul_blade_vec fun a ↦ by rw [← orth_append]; exact sum_mul_orth u _ a
  rw [← mul_vec_mul_mul_vec hα, ← smul_blade_append_cons, ← smul_blade_append_cons,
    Clifford.smul_mul, Clifford.mul_smul, smul_smul, ← pow_add]

private lemma sq_of_pow_mul {c x y e : R} {N : ℕ} (h : c ^ N * x = e * c * y) (he : e ^ 2 = 1) :
    c ^ (2 * N) * x ^ 2 = c ^ 2 * y ^ 2 := by
  linear_combination (c ^ N * x + e * c * y) * h + c ^ 2 * y ^ 2 * he

/-- The induction step, for `‖u‖² ≠ 0` in an integral domain. -/
private theorem holds_cons [IsDomain R] (u : κ → R) {r p q : ℕ} (U : Fin r → κ → R)
    (P : Fin p → κ → R) (Q : Fin q → κ → R) (hu : ∑ i, u i ^ 2 ≠ 0)
    (ih : Holds (orth u U) (orth u P) (orth u Q)) : Holds (Fin.cons u U) P Q := by
  have key := fun L ↦ congrFun (pow_smul_mul_blade_append u U P Q) L
  simp only [Pi.smul_apply, smul_eq_mul] at key
  refine ⟨fun L hL ↦ ?_, ?_⟩
  · have h := key L
    rw [ih.1 L hL, mul_zero, mul_eq_zero] at h
    exact h.resolve_left (pow_ne_zero _ hu)
  have hs : ((-1 : R) ^ (r + p)) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  refine mul_left_cancel₀ (pow_ne_zero (2 * (r + p + (r + q))) hu) ?_
  calc (∑ i, u i ^ 2) ^ (2 * (r + p + (r + q))) * ∑ L with L.card = p + q,
          mul (blade (Fin.append (Fin.cons u U) P)) (blade (Fin.append (Fin.cons u U) Q)) L ^ 2
      = (∑ i, u i ^ 2) ^ 2 * ∑ L with L.card = p + q,
          mul (blade (Fin.append (orth u U) (orth u P)))
            (blade (Fin.append (orth u U) (orth u Q))) L ^ 2 := by
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun L _ ↦ sq_of_pow_mul (key L) hs
    _ = ((∑ i, u i ^ 2) * gramDet (orth u U)) *
          ((∑ i, u i ^ 2) * gramDet (orth u (Fin.append U (Fin.append P Q)))) := by
        rw [ih.2, orth_append, orth_append]
        ring
    _ = _ := by
        rw [gramDet_orth', gramDet_orth', Fin.append_cons, gramDet_comp_cast]
        ring

/-- The universal ring: polynomials over `ℤ` in the coordinates of the vectors. -/
private abbrev UnivRing (κ : Type*) (r p q : ℕ) := MvPolynomial ((Fin r ⊕ Fin p ⊕ Fin q) × κ) ℤ

/-- The universal vectors `U`. -/
private noncomputable def univU (r p q : ℕ) : Fin r → κ → UnivRing κ r p q :=
  fun a j ↦ MvPolynomial.X (Sum.inl a, j)

/-- The universal vectors `P`. -/
private noncomputable def univP (r p q : ℕ) : Fin p → κ → UnivRing κ r p q :=
  fun a j ↦ MvPolynomial.X (Sum.inr (Sum.inl a), j)

/-- The universal vectors `Q`. -/
private noncomputable def univQ (r p q : ℕ) : Fin q → κ → UnivRing κ r p q :=
  fun a j ↦ MvPolynomial.X (Sum.inr (Sum.inr a), j)

/-- Ring homomorphisms preserve the conclusions. -/
private theorem holds_map {S : Type*} [CommRing S] (f : R →+* S) {r p q : ℕ}
    {U : Fin r → κ → R} {P : Fin p → κ → R} {Q : Fin q → κ → R} (h : Holds U P Q)
    {U' : Fin r → κ → S} {P' : Fin p → κ → S} {Q' : Fin q → κ → S}
    (hU : ∀ a j, f (U a j) = U' a j) (hP : ∀ a j, f (P a j) = P' a j)
    (hQ : ∀ a j, f (Q a j) = Q' a j) : Holds U' P' Q' := by
  obtain rfl : U' = fun a j ↦ f (U a j) := by funext a j; exact (hU a j).symm
  obtain rfl : P' = fun a j ↦ f (P a j) := by funext a j; exact (hP a j).symm
  obtain rfl : Q' = fun a j ↦ f (Q a j) := by funext a j; exact (hQ a j).symm
  have e : ∀ L, mul (blade (Fin.append (fun a j ↦ f (U a j)) fun a j ↦ f (P a j)))
      (blade (Fin.append (fun a j ↦ f (U a j)) fun a j ↦ f (Q a j))) L =
        f (mul (blade (Fin.append U P)) (blade (Fin.append U Q)) L) := by
    intro L
    rw [← apply_append_ringHom, ← apply_append_ringHom, ← map_blade, ← map_blade,
      ← Clifford.map_mul]
  refine ⟨fun L hL ↦ by rw [e, h.1 L hL, map_zero], ?_⟩
  have h₂ := congrArg f h.2
  rw [map_sum] at h₂
  simp only [map_pow, ← e] at h₂
  rw [h₂, map_mul, map_gramDet, map_gramDet, apply_append_ringHom, apply_append_ringHom]

/-- The conclusions for the universal vectors give them for all vectors. -/
private theorem holds_of_univ {r p q : ℕ}
    (h : Holds (univU (κ := κ) r p q) (univP r p q) (univQ r p q))
    (U : Fin r → κ → R) (P : Fin p → κ → R) (Q : Fin q → κ → R) : Holds U P Q :=
  holds_map (MvPolynomial.eval₂Hom (Int.castRingHom R)
      fun x ↦ Sum.elim U (Sum.elim P Q) x.1 x.2) h
    (fun a j ↦ by simp [univU]) (fun a j ↦ by simp [univP]) (fun a j ↦ by simp [univQ])

omit [LinearOrder κ] in
private lemma sum_sq_univU_ne_zero [Nonempty κ] {r p q : ℕ} (a : Fin r) :
    ∑ i, univU (κ := κ) r p q a i ^ 2 ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ ↦ (1 : ℤ)) h
  simp [univU] at this

private theorem holds_univ (r : ℕ) :
    ∀ p q : ℕ, Holds (univU (κ := κ) r p q) (univP r p q) (univQ r p q) := by
  induction r with
  | zero => exact fun p q ↦ holds_zero _ _ _
  | succ r ih =>
    intro p q
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · exact holds_of_isEmpty _ _ _
    rw [← Fin.cons_self_tail (univU (r + 1) p q)]
    exact holds_cons _ _ _ _ (sum_sq_univU_ne_zero 0) (holds_of_univ (ih p q) _ _ _)

end Grade

open Grade

/-- The product of the blades `U ∧ P` and `U ∧ Q` has no component of grade above `p + q`. -/
theorem mul_blade_append_eq_zero {r p q : ℕ} (U : Fin r → κ → R) (P : Fin p → κ → R)
    (Q : Fin q → κ → R) {L : Finset κ} (hL : p + q < L.card) :
    mul (blade (Fin.append U P)) (blade (Fin.append U Q)) L = 0 :=
  (holds_of_univ (holds_univ r p q) U P Q).1 L hL

/-- The component of grade `p + q` of the product of the blades `U ∧ P` and `U ∧ Q` has squared
norm `D(U) D(U, P, Q)`. -/
theorem sum_sq_mul_blade_append {r p q : ℕ} (U : Fin r → κ → R) (P : Fin p → κ → R)
    (Q : Fin q → κ → R) :
    ∑ L with L.card = p + q, mul (blade (Fin.append U P)) (blade (Fin.append U Q)) L ^ 2 =
      gramDet U * gramDet (Fin.append U (Fin.append P Q)) :=
  (holds_of_univ (holds_univ r p q) U P Q).2

end Clifford

end SoS

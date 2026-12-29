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

public import LeanPool.SumOfSquares.Proof

/-!
# The calculus of sum-of-squares proofs

* **Products** (`SoS.Derives.mul`): degrees and widths add, sizes multiply. An inequality
  constraint in both products appears squared, and the square moves into the sum-of-squares
  multiplier, at no cost in size. A single term `s ∏_{p ∈ S} p` (`SoS.Derives.mul_prod`), finite
  products (`SoS.Derives.prod`), and powers
  (`SoS.Derives.pow`, which uses the hypotheses only for odd exponents).
* **Using a proof from hypotheses** (`SoS.Derives.apply`), the way facts are used: substitute
  polynomials `φ` of degree `≤ e` and `‖·‖₁ ≤ L`, `L ≥ 1`, into a proof from `B` of degree `k`,
  with at most `q` hypotheses in each term of the proof and size `Z`. If `A` proves each
  substituted inequality `b[φ]` of `B` with at most `q'` hypotheses in each term of the proof and
  derives each substituted equality, in degree `deg b[φ] + d` with size `c ‖b[φ]‖₁`, `c ≥ 1`, then
  `A` proves `g[φ]` in degree `k e + q_bar d`, with at most `q q'` hypotheses in each term of the
  proof, and size `c^q_bar L^k Z`, where `q_bar = max q 1`.
* **Substitution** (`SoS.Derives.subst`) into the system itself, `A ↦ A.map φ`: degree `k e`,
  size `L^k Z`; **renaming** the indeterminates (`SoS.Derives.rename_vars`,
  `SoS.DerivesEq.rename_vars`) changes neither.
* **Composition** (`SoS.Derives.trans`) is the case `φ = X`: degree `k + q_bar d`, size `c^q_bar Z`.
* The same for derived equalities, which need only the equalities of `B`: `SoS.DerivesEq.apply`
  gives degree `k e + d` and size `c L^k Z` for `c ≥ 0`, `SoS.DerivesEq.subst` degree `k e` and
  size `L^k Z`, and `SoS.DerivesEq.trans` degree `k + d` and size `c Z`.
* **Evaluation** (`SoS.DerivesEq.sub_C_eval`): the equalities `X i = p i`, `|p i| ≤ 1`, derive
  `T = T(p)` for every polynomial `T`, in degree `deg T` with size `2 deg T ‖T‖₁`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {σ τ : Type*}

/-- A sum over a list of sums over a list. -/
private theorem list_sum_map_flatMap {α β γ M : Type*} [AddCommMonoid M] (l : List α) (l' : List β)
    (G : α → β → γ) (f : γ → M) :
    ((l.flatMap fun a ↦ l'.map (G a)).map f).sum =
      (l.map fun a ↦ (l'.map fun b ↦ f (G a b)).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih, Function.comp_def]

private theorem list_sum_mul_list_sum {α β R : Type*} [CommSemiring R] (l : List α) (l' : List β)
    (f : α → R) (g : β → R) :
    (l.map f).sum * (l'.map g).sum = (l.map fun a ↦ (l'.map fun b ↦ f a * g b).sum).sum := by
  rw [← List.sum_map_mul_right]
  exact congrArg List.sum (List.map_congr_left fun a _ ↦ (List.sum_map_mul_left _ _ _).symm)

namespace Certificate

variable {A : System σ}

open Classical in
/-- The product of two certificates: the products `s ∏_S p` and `s' ∏_T p` multiply to
`s s' (∏_{S ∩ T} p)² ∏_{S ∆ T} p`, and every term `r h` is multiplied by the value of the other
certificate (by its products only, for the terms of the second one). -/
noncomputable def mul (c c' : Certificate A) : Certificate A where
  pos := c.pos.flatMap fun t ↦ c'.pos.map fun t' ↦
    (symmDiff t.1 t'.1, t.2 * t'.2 * (∏ p ∈ t.1 ∩ t'.1, p) ^ 2)
  ideal := (c.ideal.mulLeft c'.value).add (c'.ideal.mulLeft c.posValue)
  subset_ineq t ht := by
    obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨u', hu', rfl⟩ := List.mem_map.1 ht
    intro p hp
    rcases Finset.mem_union.1 (Finset.symmDiff_subset_union (Finset.mem_coe.1 hp)) with h | h
    · exact c.subset_ineq u hu h
    · exact c'.subset_ineq u' hu' h
  isSumSq_pos t ht := by
    obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨u', hu', rfl⟩ := List.mem_map.1 ht
    exact ((c.isSumSq_pos u hu).mul (c'.isSumSq_pos u' hu')).mul (IsSumSq.sq _)

theorem value_mul (c c' : Certificate A) : (c.mul c').value = c.value * c'.value := by
  classical
  have hpos : (c.mul c').posValue = c.posValue * c'.posValue := by
    simp only [mul, posValue]
    rw [list_sum_map_flatMap, list_sum_mul_list_sum]
    refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
    refine congrArg List.sum (List.map_congr_left fun t' _ ↦ ?_)
    convert congrArg (t.2 * t'.2 * ·) (prod_mul_prod_eq_sq_mul_prod (fun p ↦ p) t.1 t'.1).symm
      using 1 <;> ring
  rw [value, hpos]
  simp only [mul, IdealCertificate.value_add, IdealCertificate.value_mulLeft, value]
  ring

theorem size_mul_le (c c' : Certificate A) : (c.mul c').size ≤ c.size * c'.size := by
  classical
  have hpos : (c.mul c').posSize ≤ c.posSize * c'.posSize := by
    simp only [mul, posSize]
    rw [list_sum_map_flatMap, list_sum_mul_list_sum]
    refine List.sum_le_sum fun t _ ↦ List.sum_le_sum fun t' _ ↦ ?_
    calc coeffNorm1 (t.2 * t'.2 * (∏ p ∈ t.1 ∩ t'.1, p) ^ 2) *
          ∏ p ∈ symmDiff t.1 t'.1, coeffNorm1 p
        ≤ coeffNorm1 t.2 * coeffNorm1 t'.2 * (∏ p ∈ t.1 ∩ t'.1, coeffNorm1 p) ^ 2 *
            ∏ p ∈ symmDiff t.1 t'.1, coeffNorm1 p := by
          gcongr
          refine (coeffNorm1_mul_le _ _).trans ?_
          gcongr
          · exact coeffNorm1_mul_le _ _
          · exact (coeffNorm1_pow_le _ 2).trans (by gcongr; exact coeffNorm1_prod_le _ _)
      _ = coeffNorm1 t.2 * (∏ p ∈ t.1, coeffNorm1 p) *
            (coeffNorm1 t'.2 * ∏ p ∈ t'.1, coeffNorm1 p) := by
          rw [mul_mul_mul_comm (coeffNorm1 t.2), prod_mul_prod_eq_sq_mul_prod]
          ring
  have hideal : (c.mul c').ideal.size ≤ c'.size * c.ideal.size + c.posSize * c'.ideal.size := by
    simp only [mul, IdealCertificate.size_add]
    refine add_le_add ((c.ideal.size_mulLeft_le _).trans ?_)
      ((c'.ideal.size_mulLeft_le _).trans ?_)
    · gcongr
      · exact c.ideal.size_nonneg
      · exact c'.coeffNorm1_value_le
    · gcongr
      · exact c'.ideal.size_nonneg
      · exact c.coeffNorm1_posValue_le
  calc (c.mul c').size ≤
      c.posSize * c'.posSize + (c'.size * c.ideal.size + c.posSize * c'.ideal.size) :=
        add_le_add hpos hideal
    _ = c.size * c'.size := by simp only [size]; ring

theorem DegreeLE.mul {c c' : Certificate A} {k k' : ℕ} (h : c.DegreeLE k) (h' : c'.DegreeLE k') :
    (c.mul c').DegreeLE (k + k') := by
  classical
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨u', hu', rfl⟩ := List.mem_map.1 ht
    have h₁ := h.1 u hu
    have h₂ := h'.1 u' hu'
    have hs := sum_add_sum_eq_two_nsmul_sum_add_sum (fun p ↦ p.totalDegree) u.1 u'.1
    rw [smul_eq_mul] at hs
    have hd : ((∏ p ∈ u.1 ∩ u'.1, p) ^ 2).totalDegree ≤ 2 * ∑ p ∈ u.1 ∩ u'.1, p.totalDegree :=
      (totalDegree_pow _ 2).trans (Nat.mul_le_mul_left 2 (totalDegree_finsetProd _ _))
    have hm := totalDegree_mul (u.2 * u'.2) ((∏ p ∈ u.1 ∩ u'.1, p) ^ 2)
    have hm' := totalDegree_mul u.2 u'.2
    dsimp only
    convert_to (u.2 * u'.2 * (∏ p ∈ u.1 ∩ u'.1, p) ^ 2).totalDegree +
      ∑ p ∈ symmDiff u.1 u'.1, p.totalDegree ≤ k + k'
    omega
  · refine IdealCertificate.DegreeLE.add ((h.2.mulLeft _).mono ?_) ((h'.2.mulLeft _).mono ?_)
    · have := totalDegree_value_le h'
      omega
    · have := totalDegree_posValue_le h
      omega

theorem WidthLE.mul {c c' : Certificate A} {q q' : ℕ} (h : c.WidthLE q) (h' : c'.WidthLE q') :
    (c.mul c').WidthLE (q + q') := by
  classical
  intro t ht
  rcases List.mem_flatMap.1 ht with ⟨u, hu, ht⟩
  obtain ⟨u', hu', rfl⟩ := List.mem_map.1 ht
  exact (card_le_card Finset.symmDiff_subset_union).trans
    ((card_union_le _ _).trans (add_le_add (h u hu) (h' u' hu')))

end Certificate

namespace DerivesEq

variable {A : System σ} {k d e : ℕ} {Z L c : ℝ}

/-- **Using a derived equality from hypotheses.** Substitute polynomials `φ` of degree `≤ e` and
`‖·‖₁ ≤ L`, `L ≥ 1`, into a derived equality from `B` of degree `k` and size `Z`. If `A` derives
each substituted equality `h[φ]` of `B` in degree `deg h[φ] + d` with size `c ‖h[φ]‖₁`, `c ≥ 0`,
then `A` derives `b[φ]` in degree `k e + d` with size `c L^k Z`. -/
theorem apply {B : System τ} {b : MvPolynomial τ ℝ} (h : DerivesEq B k Z b)
    (φ : τ → MvPolynomial σ ℝ)
    (hφ : ∀ j, (φ j).totalDegree ≤ e) (hL : 1 ≤ L) (hφn : ∀ j, coeffNorm1 (φ j) ≤ L)
    (hc : 0 ≤ c)
    (hEq : ∀ b ∈ B.eq,
      DerivesEq A ((aeval φ b).totalDegree + d) (c * coeffNorm1 (aeval φ b)) (aeval φ b)) :
    DerivesEq A (k * e + d) (c * (L ^ k * Z)) (aeval φ b) := by
  obtain ⟨cert, rfl, hdeg, hsize⟩ := h
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  -- One term `r h` at a time.
  have hterm : ∀ t ∈ cert.terms, DerivesEq A (k * e + d)
      (c * L ^ k * (coeffNorm1 t.2 * coeffNorm1 t.1)) (aeval φ (t.2 * t.1)) := by
    intro t ht
    have hdt := hdeg t ht
    rw [map_mul]
    refine ((hEq t.1 (cert.mem_eq t ht)).mul_left (aeval φ t.2)).mono ?_ ?_
    · have h₁ := totalDegree_aeval_le t.2 fun i _ ↦ hφ i
      have h₂ := totalDegree_aeval_le t.1 fun i _ ↦ hφ i
      have h₃ : (t.2.totalDegree + t.1.totalDegree) * e ≤ k * e := Nat.mul_le_mul_right e hdt
      rw [add_mul] at h₃
      omega
    · calc coeffNorm1 (aeval φ t.2) * (c * coeffNorm1 (aeval φ t.1))
          ≤ (coeffNorm1 t.2 * L ^ t.2.totalDegree) *
              (c * (coeffNorm1 t.1 * L ^ t.1.totalDegree)) := by
            gcongr <;> exact coeffNorm1_aeval_le φ hL hφn _
        _ = c * L ^ (t.2.totalDegree + t.1.totalDegree) * (coeffNorm1 t.2 * coeffNorm1 t.1) := by
            ring
        _ ≤ c * L ^ k * (coeffNorm1 t.2 * coeffNorm1 t.1) := by gcongr
  -- Sum the terms.
  have hsum := list_sum cert.terms hterm
  rw [List.sum_map_mul_left] at hsum
  refine (hsum.mono_size ?_).congr ?_
  · rw [mul_assoc]
    gcongr
    exact hsize
  · rw [IdealCertificate.value, map_list_sum, List.map_map]
    rfl

/-- **Substitution** into the system: replacing the variables by polynomials `φ j` of degree
`≤ e` and `‖·‖₁ ≤ L`, `L ≥ 1`, gives a derived equality from `A.map φ` of degree `k e` and size
`L^k Z`. -/
theorem subst {b : MvPolynomial σ ℝ} (h : DerivesEq A k Z b) (φ : σ → MvPolynomial τ ℝ)
    (hφ : ∀ j, (φ j).totalDegree ≤ e) (hL : 1 ≤ L) (hφn : ∀ j, coeffNorm1 (φ j) ≤ L) :
    DerivesEq (A.map φ) (k * e) (L ^ k * Z) (aeval φ b) := by
  have := h.apply φ hφ hL hφn (c := 1) (d := 0) zero_le_one fun b hb ↦ by
    simpa using of_mem (A := A.map φ) (k := (aeval φ b).totalDegree)
      (Set.mem_image_of_mem _ hb) le_rfl
  simpa using this

/-- **Renaming** the indeterminates along `e`: the same degree and size. -/
theorem rename_vars (e : σ → τ) {b : MvPolynomial σ ℝ} (h : DerivesEq A k Z b) :
    DerivesEq (A.map (X ∘ e)) k Z (MvPolynomial.rename e b) := by
  rw [rename_eq_aeval]
  simpa using h.subst (X ∘ e) (e := 1) (L := 1) (fun _ ↦ (totalDegree_X _).le) le_rfl
    (fun _ ↦ (coeffNorm1_X _).le)

/-- **Composition.** If `A` derives every equality of `B` in degree `deg h + d` with size
`c ‖h‖₁`, `c ≥ 0`, then a derived equality from `B` of degree `k` and size `Z` gives one from `A`
of degree `k + d` and size `c Z`. -/
theorem trans {B : System σ} {b : MvPolynomial σ ℝ} (hc : 0 ≤ c)
    (hEq : ∀ h ∈ B.eq, DerivesEq A (h.totalDegree + d) (c * coeffNorm1 h) h)
    (h : DerivesEq B k Z b) : DerivesEq A (k + d) (c * Z) b := by
  have := h.apply (A := A) (d := d) X (e := 1) (L := 1) (fun j ↦ by simp) le_rfl
    (fun j ↦ by simp [coeffNorm1_X]) hc
    (fun b hb ↦ by simp only [aeval_X_left_apply]; exact hEq b hb)
  simpa [aeval_X_left_apply] using this

/-- The equalities `X i = p i` derive `m = m(p)` for a monomial `m = ∏_{i ∈ s} X i`, together with
its degree and `‖m‖₁` bounds. -/
private theorem prod_X_sub_C_eval (p : σ → ℝ) (hp : ∀ i, |p i| ≤ 1) (s : Multiset σ) :
    DerivesEq (System.eqs (Set.range fun i ↦ X i - C (p i))) (Multiset.card s)
        (2 * Multiset.card s) ((s.map X).prod - C (eval p (s.map X).prod)) ∧
      ((s.map X).prod : MvPolynomial σ ℝ).totalDegree ≤ Multiset.card s ∧
      coeffNorm1 ((s.map X).prod : MvPolynomial σ ℝ) ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simpa using DerivesEq.zero _ 0 le_rfl
  | cons i s ih =>
    obtain ⟨h, hd, hn⟩ := ih
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have hmem : X i - C (p i) ∈ (System.eqs (Set.range fun i ↦ X i - C (p i))).eq := ⟨i, rfl⟩
    have hXd : (X i - C (p i) : MvPolynomial σ ℝ).totalDegree ≤ 1 :=
      (totalDegree_sub_le_of_le (totalDegree_X i).le (totalDegree_C (p i)).le).trans (by simp)
    have hXn : coeffNorm1 (X i - C (p i) : MvPolynomial σ ℝ) ≤ 2 :=
      (coeffNorm1_sub_le_of_le (coeffNorm1_X i).le (coeffNorm1_C (p i)).le).trans
        (by linarith [hp i])
    refine ⟨?_, (totalDegree_mul_le_of_le (totalDegree_X i).le hd).trans (by omega), ?_⟩
    · have h1 := DerivesEq.ideal hmem ((s.map X).prod) (k := Multiset.card s + 1) (by omega)
      have h2 := (h.C_mul (p i)).mono_degree (Nat.le_succ _)
      refine ((h1.add h2).mono_size ?_).congr ?_
      · have h3 := mul_le_mul hn hXn (coeffNorm1_nonneg _) zero_le_one
        have h4 := mul_le_mul_of_nonneg_right (hp i)
          (by positivity : (0 : ℝ) ≤ 2 * ↑(Multiset.card s))
        push_cast
        linarith
      · rw [map_mul, eval_X, C_mul]
        ring
    · rw [coeffNorm1_X_mul]
      exact hn

/-- **Evaluation.** The equalities `X i = p i`, `|p i| ≤ 1`, derive `T = T(p)` for every
polynomial `T`, in degree `deg T` with size `2 deg T ‖T‖₁`. -/
theorem sub_C_eval (p : σ → ℝ) (hp : ∀ i, |p i| ≤ 1) (T : MvPolynomial σ ℝ) :
    DerivesEq (System.eqs (Set.range fun i ↦ X i - C (p i))) T.totalDegree
      (2 * T.totalDegree * coeffNorm1 T) (T - C (eval p T)) := by
  classical
  have hmon : ∀ m : σ →₀ ℕ, (monomial m 1 : MvPolynomial σ ℝ) = (m.toMultiset.map X).prod := by
    intro m
    rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index
      (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), monomial_eq, C_1, one_mul]
  have hterm : ∀ m ∈ T.support, DerivesEq (System.eqs (Set.range fun i ↦ X i - C (p i)))
      T.totalDegree (|T.coeff m| * (2 * T.totalDegree))
      (C (T.coeff m) * (monomial m 1 - C (eval p (monomial m 1)))) := by
    intro m hm
    have hdeg : Multiset.card m.toMultiset ≤ T.totalDegree := by
      rw [Finsupp.card_toMultiset]
      exact le_totalDegree hm
    rw [hmon]
    exact ((prod_X_sub_C_eval p hp _).1.mono hdeg (by gcongr)).C_mul _
  refine ((DerivesEq.sum T.support hterm).mono_size ?_).congr ?_
  · rw [← sum_mul, coeffNorm1]
    exact (mul_comm _ _).le
  · have hT : eval p T = ∑ m ∈ T.support, T.coeff m * eval p (monomial m 1) := by
      conv_lhs => rw [T.as_sum, map_sum]
      simp only [eval_monomial, one_mul]
    simp_rw [mul_sub, sum_sub_distrib, C_mul_monomial, mul_one, ← C_mul, ← map_sum, ← hT]
    rw [← T.as_sum]

end DerivesEq

namespace Derives

variable {A B : System σ} {k k₁ k₂ q q₁ q₂ q' d e : ℕ} {Z Z₁ Z₂ L c : ℝ}
  {g g₁ g₂ : MvPolynomial σ ℝ}

/-- **Products**: degrees and widths add, sizes multiply. -/
theorem mul (h₁ : Derives A k₁ q₁ Z₁ g₁) (h₂ : Derives A k₂ q₂ Z₂ g₂) :
    Derives A (k₁ + k₂) (q₁ + q₂) (Z₁ * Z₂) (g₁ * g₂) := by
  obtain ⟨c₁, rfl, hd₁, hw₁, hs₁⟩ := h₁
  obtain ⟨c₂, rfl, hd₂, hw₂, hs₂⟩ := h₂
  exact ⟨c₁.mul c₂, Certificate.value_mul c₁ c₂, hd₁.mul hd₂, hw₁.mul hw₂,
    (Certificate.size_mul_le c₁ c₂).trans (mul_le_mul hs₁ hs₂ c₂.size_nonneg
      (c₁.size_nonneg.trans hs₁))⟩

/-- **Finite products**: degrees and numbers of hypotheses in each term of the proof add, sizes
multiply. -/
theorem prod {ι : Type*} (T : Finset ι) {b : ι → MvPolynomial σ ℝ} {k q : ι → ℕ} {Z : ι → ℝ}
    (h : ∀ j ∈ T, Derives A (k j) (q j) (Z j) (b j)) :
    Derives A (∑ j ∈ T, k j) (∑ j ∈ T, q j) (∏ j ∈ T, Z j) (∏ j ∈ T, b j) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using one A
  | insert a T ha ih =>
    rw [sum_insert ha, sum_insert ha, prod_insert ha, prod_insert ha]
    exact (h a (mem_insert_self a T)).mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))

/-- **A single term**: a sum of squares `s` times a product of inequality constraints `S`, in
degree `deg s + ∑_{p ∈ S} deg p`, with `|S|` constraints in the product, and size
`‖s‖₁ ∏_{p ∈ S} ‖p‖₁`. -/
theorem mul_prod {S : Finset (MvPolynomial σ ℝ)} (hS : (S : Set (MvPolynomial σ ℝ)) ⊆ A.ineq)
    {s : MvPolynomial σ ℝ} (hs : IsSumSq s) (hk : s.totalDegree + ∑ p ∈ S, p.totalDegree ≤ k)
    (hq : S.card ≤ q) :
    Derives A k q (coeffNorm1 s * ∏ p ∈ S, coeffNorm1 p) (s * ∏ p ∈ S, p) := by
  have h := (prod S (q := fun _ ↦ 1) (b := fun p ↦ p) (k := fun p ↦ p.totalDegree)
    (Z := coeffNorm1) fun p hp ↦ of_mem (hS hp) le_rfl le_rfl).mul_left hs
  exact (h.mono_degree hk).mono_width (by simpa using hq)

/-- **Powers**: `g^n = (g^{⌊n/2⌋})² g^{n mod 2}`, so the hypotheses enter only for odd `n`. -/
theorem pow (h : Derives A k q Z g) (n : ℕ) :
    Derives A (n * k) (n % 2 * q) (Z ^ n) (g ^ n) := by
  have h₁ := (prod (range (n % 2)) (b := fun _ ↦ g) (k := fun _ ↦ k) (Z := fun _ ↦ Z)
    fun _ _ ↦ h).mul_left (IsSumSq.sq (g ^ (n / 2)))
  simp only [sum_const, card_range, smul_eq_mul, prod_const] at h₁
  have e : g ^ n = (g ^ (n / 2)) ^ 2 * g ^ (n % 2) := by
    rw [← pow_mul, ← pow_add, mul_comm, Nat.div_add_mod]
  refine (h₁.mono ?_ ?_).congr e.symm
  · have := totalDegree_pow_le_of_le 2 (totalDegree_pow_le_of_le (n / 2) h.totalDegree_le)
    have h2 : 2 * (n / 2 * k) + n % 2 * k = n * k := by
      rw [← mul_assoc, ← add_mul, Nat.div_add_mod]
    omega
  · have eZ : Z ^ n = (Z ^ (n / 2)) ^ 2 * Z ^ (n % 2) := by
      rw [← pow_mul, ← pow_add, mul_comm, Nat.div_add_mod]
    rw [eZ]
    exact mul_le_mul_of_nonneg_right
      (coeffNorm1_pow_le_of_le (coeffNorm1_pow_le_of_le h.coeffNorm1_le _) 2)
      (pow_nonneg h.size_nonneg _)

/-- **Using a proof from hypotheses.** Substitute polynomials `φ` of degree `≤ e` and
`‖·‖₁ ≤ L`, `L ≥ 1`, into a proof from `B` of degree `k`, with at most `q` hypotheses in each term
of the proof and size `Z`. If `A` proves each substituted inequality `b[φ]` of `B` with at most
`q'` hypotheses in each term of the proof and derives each substituted equality, in degree
`deg b[φ] + d` with size `c ‖b[φ]‖₁`, `c ≥ 1`, then `A` proves `g[φ]` in degree
`k e + max q 1 · d`, with at most `q q'` hypotheses in each term of the proof, and size
`c^(max q 1) L^k Z`. -/
theorem apply {B : System τ} {g : MvPolynomial τ ℝ} (h : Derives B k q Z g)
    (φ : τ → MvPolynomial σ ℝ)
    (hφ : ∀ j, (φ j).totalDegree ≤ e) (hL : 1 ≤ L) (hφn : ∀ j, coeffNorm1 (φ j) ≤ L)
    (hc : 1 ≤ c)
    (hB : ∀ b ∈ B.ineq, Derives A ((aeval φ b).totalDegree + d) q' (c * coeffNorm1 (aeval φ b))
      (aeval φ b))
    (hEq : ∀ b ∈ B.eq,
      DerivesEq A ((aeval φ b).totalDegree + d) (c * coeffNorm1 (aeval φ b)) (aeval φ b)) :
    Derives A (k * e + max q 1 * d) (q * q') (c ^ max q 1 * (L ^ k * Z)) (aeval φ g) := by
  classical
  obtain ⟨cert, rfl, hdeg, hwid, hsize⟩ := h
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hq1 : q ≤ max q 1 := le_max_left q 1
  set K : ℝ := c ^ max q 1 * L ^ k with hK
  -- The norm and degree of a substituted polynomial.
  have hn : ∀ p : MvPolynomial τ ℝ, coeffNorm1 (aeval φ p) ≤ coeffNorm1 p * L ^ p.totalDegree :=
    fun p ↦ coeffNorm1_aeval_le φ hL hφn p
  have hdg : ∀ p : MvPolynomial τ ℝ, (aeval φ p).totalDegree ≤ p.totalDegree * e :=
    fun p ↦ totalDegree_aeval_le p fun i _ ↦ hφ i
  -- One term `s ∏_{b ∈ S} b` at a time.
  have hpos : ∀ t ∈ cert.pos, Derives A (k * e + max q 1 * d) (q * q')
      (K * (coeffNorm1 t.2 * ∏ b ∈ t.1, coeffNorm1 b)) (aeval φ (t.2 * ∏ b ∈ t.1, b)) := by
    intro t ht
    have hS := cert.subset_ineq t ht
    have hcard : t.1.card ≤ q := hwid t ht
    have hdt := hdeg.1 t ht
    have hP := prod t.1 (b := fun b ↦ aeval φ b) (k := fun b ↦ (aeval φ b).totalDegree + d)
      (Z := fun b ↦ c * coeffNorm1 (aeval φ b)) fun b hb ↦ hB b (hS hb)
    have hM := hP.mul_left ((cert.isSumSq_pos t ht).map (aeval φ))
    rw [map_mul, map_prod]
    refine (hM.mono ?_ ?_).mono_width (by simpa using Nat.mul_le_mul_right q' hcard)
    · -- the degree
      have h₁ : ∑ b ∈ t.1, ((aeval φ b).totalDegree + d) ≤ (∑ b ∈ t.1, b.totalDegree) * e +
          t.1.card * d := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, sum_mul]
        exact Nat.add_le_add (sum_le_sum fun b _ ↦ hdg b) le_rfl
      have h₂ := hdg t.2
      have h₃ : (t.2.totalDegree + ∑ b ∈ t.1, b.totalDegree) * e ≤ k * e :=
        Nat.mul_le_mul_right e hdt
      have h₄ : t.1.card * d ≤ max q 1 * d := Nat.mul_le_mul_right d (hcard.trans hq1)
      rw [add_mul] at h₃
      omega
    · -- the size
      have h₁ : ∏ b ∈ t.1, (c * coeffNorm1 (aeval φ b)) ≤
          c ^ t.1.card * ((∏ b ∈ t.1, coeffNorm1 b) * L ^ (∑ b ∈ t.1, b.totalDegree)) := by
        rw [prod_mul_distrib, prod_const, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
        gcongr with b
        exact hn b
      calc coeffNorm1 (aeval φ t.2) * ∏ b ∈ t.1, (c * coeffNorm1 (aeval φ b))
          ≤ (coeffNorm1 t.2 * L ^ t.2.totalDegree) *
              (c ^ t.1.card * ((∏ b ∈ t.1, coeffNorm1 b) * L ^ (∑ b ∈ t.1, b.totalDegree))) := by
            gcongr
            exact hn t.2
        _ = c ^ t.1.card * L ^ (t.2.totalDegree + ∑ b ∈ t.1, b.totalDegree) *
              (coeffNorm1 t.2 * ∏ b ∈ t.1, coeffNorm1 b) := by ring
        _ ≤ c ^ max q 1 * L ^ k * (coeffNorm1 t.2 * ∏ b ∈ t.1, coeffNorm1 b) := by
            gcongr
            exact hcard.trans hq1
  -- The terms `r h`, by substitution into the derived equality they form.
  have hideal : Derives A (k * e + max q 1 * d) (q * q') (K * cert.ideal.size)
      (aeval φ cert.ideal.value) := by
    refine (DerivesEq.apply ⟨cert.ideal, rfl, hdeg.2, le_rfl⟩ φ hφ hL hφn hc0 hEq).derives.mono
      ?_ ?_
    · have : d ≤ max q 1 * d := Nat.le_mul_of_pos_left d (lt_max_of_lt_right Nat.one_pos)
      omega
    · rw [hK, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hc (lt_max_of_lt_right Nat.one_pos).ne')
        (mul_nonneg (pow_nonneg hL0 _) cert.ideal.size_nonneg)
  -- Sum the terms.
  have hsum := (list_sum cert.pos hpos).add hideal
  rw [List.sum_map_mul_left, ← mul_add] at hsum
  refine (hsum.mono_size ?_).congr ?_
  · rw [hK, mul_assoc]
    gcongr
    exact hsize
  · rw [Certificate.value, Certificate.posValue, map_add, map_list_sum, List.map_map]
    rfl

/-- **Substitution** into the system: replacing the variables by polynomials `φ j` of degree
`≤ e` and `‖·‖₁ ≤ L`, `L ≥ 1`, gives a proof from `A.map φ` of degree `k e` and size `L^k Z`. -/
theorem subst (h : Derives A k q Z g) (φ : σ → MvPolynomial τ ℝ)
    (hφ : ∀ j, (φ j).totalDegree ≤ e) (hL : 1 ≤ L) (hφn : ∀ j, coeffNorm1 (φ j) ≤ L) :
    Derives (A.map φ) (k * e) q (L ^ k * Z) (aeval φ g) := by
  have := h.apply φ hφ hL hφn (c := 1) (d := 0) (q' := 1) le_rfl
    (fun b hb ↦ by
      simpa using of_mem (A := A.map φ) (k := (aeval φ b).totalDegree) (q := 1)
        (Set.mem_image_of_mem _ hb) le_rfl)
    (fun b hb ↦ by
      simpa using DerivesEq.of_mem (A := A.map φ) (k := (aeval φ b).totalDegree)
        (Set.mem_image_of_mem _ hb) le_rfl)
  simpa using this

/-- **Renaming** the indeterminates along `e`: the same degree, number of hypotheses in each term
of the proof, and size. -/
theorem rename_vars (e : σ → τ) (h : Derives A k q Z g) :
    Derives (A.map (X ∘ e)) k q Z (MvPolynomial.rename e g) := by
  rw [rename_eq_aeval]
  simpa using h.subst (X ∘ e) (e := 1) (L := 1) (fun _ ↦ (totalDegree_X _).le) le_rfl
    (fun _ ↦ (coeffNorm1_X _).le)

/-- **Composition.** If `A` proves every inequality of `B` with at most `q'` hypotheses in each
term of the proof and derives every equality of `B`, in degree `deg b + d` with size `c ‖b‖₁`,
`c ≥ 1`, then a proof from `B` of degree `k`, with at most `q` hypotheses in each term of the
proof, and size `Z` gives one from `A` of degree `k + max q 1 · d`, with at most `q q'` hypotheses
in each term of the proof, and size `c^(max q 1) Z`. -/
theorem trans (hc : 1 ≤ c)
    (hB : ∀ b ∈ B.ineq, Derives A (b.totalDegree + d) q' (c * coeffNorm1 b) b)
    (hEq : ∀ b ∈ B.eq, DerivesEq A (b.totalDegree + d) (c * coeffNorm1 b) b)
    (h : Derives B k q Z g) : Derives A (k + max q 1 * d) (q * q') (c ^ max q 1 * Z) g := by
  have := h.apply (A := A) (d := d) (q' := q') X (e := 1) (L := 1) (fun j ↦ by simp) le_rfl
    (fun j ↦ by simp [coeffNorm1_X]) hc
    (fun b hb ↦ by simp only [aeval_X_left_apply]; exact hB b hb)
    (fun b hb ↦ by simp only [aeval_X_left_apply]; exact hEq b hb)
  simpa [aeval_X_left_apply] using this

end Derives

end SoS

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Seesaw.MovedVacuumComb
public import LeanPool.GeneralizedRiemannHypothesis.New.Seesaw.EdgePair
public import LeanPool.GeneralizedRiemannHypothesis.New.Seesaw.NamesAtSplitLevel

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

This file: Denominator control under adjoints and conjugation; membership in the glued lattice.
Evaluated vacua are admissible translates of the neighbour-lattice vacuum, the sum τ_N. -/

@[expose] public section

namespace GRH

open AddSubgroup Finset Grading Kronecker stdLattice Matrix RingHom Space Valued Weil WeilData

variable {E n n₀ : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Fintype n] {q : ℕ}

section

attribute [local simp] mem_intGL weightedTranslations

/-- For an integral finite adele β, the function on ι ⊕ κ equal to β on ι and to its conjugate
βBar on κ. -/
noncomputable def selfOrConj {ι κ} (β : Ô E) (j : ι ⊕ κ) := ite j.isLeft β.val (star β)

lemma mulVec_mem_weightedTranslations {M : Matrix n n₀ _} (h : IsIntMatrix (Ô E) M) {d d' y} (hy :
  y ∈ weightedTranslations q d) (h' : ∀ i j u, v (d i u) ≠ v (d' j u) → M i j (star u) = 0) :
  Mᴴ *ᵥ y ∈ weightedTranslations q d' := mulVec_eq_sum y _ ▸ sum_mem fun i _ j ↦ by
  simp_all [mem_Ô, IsIntMatrix]
  grind +splitImp [mul_left_comm, mul_le_one, mul_eq_zero]

lemma star_mem_weightedTranslations {ι X c} (h : c ∈ Ô E) {d x} (hx : x ∈ weightedTranslations q d)
  (f : X → ι) : (fun i ↦ c * star (x (f i))) ∈ weightedTranslations q (star <| d <|
  f ·) := by simp_all [mul_left_comm, mul_le_one, mem_Ô]

lemma inv_xFin_mulVec_mem_of_spansLattice {E : Type} [Field E] [CMType E]
    [Finite n₀] {s N a π u c} {V :
  Space E n s} {Y : Grading V N (n₀ ⊕ _) q} (hL : Y.SpansLattice a π u) (x : _ → _) (h₂ :
  c ∈ Ô E) (hs : Odd q) {v} (h : ∀ i, x (.inl i) ∈ Ô E) (h₁ : star ↑π * x (.inr ()) ∈ Ô E) (hv :
  ∀ i, v (Y.indexEquiv i) = i.elim x (if 2 * ·.val + 1 = q then u *
  (π⁻¹ * x (.inr ()) + c) else 0)) i : (V.xFin⁻¹.val *ᵥ v) i ∈ Ô E := by
  let := Fintype.ofFinite n₀
  obtain ⟨k, hk, hx⟩ := hL
  have coordinates : v = V.xFin.val *ᵥ k⁻¹ *ᵥ Subtype.val ∘ (((⟨_, h ·⟩) ⊕ᵥ fun _ ↦
    ⟨_, h₁⟩) ⊕ᵥ (if 2 * ·.val + 1 = q then ⟨_, h₂⟩ else 0)) ∘
    Y.indexEquiv.symm := by
    simp [funext_iff, reindex_equiv Y.indexEquiv, gradedLatticeBasis, *,
    diagonal, -mul_ite, entrywise, apply_ite Subtype.val]
    grind [star_mul, star_one, π.inv_mul]
  rw [coordinates]
  simp only [coe_units_inv, mulVec_mulVec, isUnits_det_units, nonsing_inv_mul_cancel_left]
  exact sum_mem (by aesop)

end


variable {E ι ι' ι'' X X' X'' μ q : Type} [Field E] [CMType E] [Fintype ι] [Fintype ι']
  [Fintype ι''] [Fintype X] [Fintype X'] [Fintype X''] [Fintype μ] [Fintype q] {ε : ι → ℤˣ}
  {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ} {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''}
  [WeilData E] {N : ℕ} [Fact N.Prime] {m : ℕ} {m' : ℕ} {m'' : ℕ} {Y : Grading V N (X ⊕ Unit) m}
  {Y' : Grading V' N (X' ⊕ _) m'} {Y'' : Grading V'' N μ m''} {a : (𝔸f E)ˣ} {π : (𝔸f E)ˣ}
  {u : ↥(unitary (𝔸f E))} (κ : (X ⊕ Unit) ⊕ X'' ⊕ Unit → _) (hL' : Y'.SpansLattice a π u)
  {P : Finset (FinPlace E)} {β : Ô E} (δ : 𝔸f E) (hN : ∀ w, ↑N ∈ w.asIdeal → δ w = 1 ∧ v (β.val w) =
      1)
  (hP : IsSplitLevel P N) (hq : IsSplitSquarefree P ↑N π) (h1 : δ * star δ = 1)
  (hG : ∀ b, star β.val * κ b ∈ Ô E ∧ selfOrConj β b * κ b ∈ Ô E) (hκ : ∀ b, κ b = 1 ∨ κ b = δ)
  (hδ : (star α * α⁻¹).val * divStar a = δ)

/-- The condition δc = c, πBarx integral, x integral off the two last indices e, e'', and x_e/π ≡
c, x_{e''}/π ≡ εBarc modulo Ô, with ε = `Weil.normNegOne`. -/
def IsNeighbourVector (π : (𝔸f E)ˣ) (δ : 𝔸f E) c (x : (X ⊕ _) ⊕ q ⊕ _ → _) := δ * c = c ∧
    (∀ i ≠ .inl (.inr ()), i ≠ .inr (.inr ()) → x i ∈ Ô E) ∧ (∀ i, star ↑π * x i ∈ Ô E) ∧ c - π⁻¹ *
    x (.inl (.inr ())) ∈ Ô E ∧ star normNegOne.val.val * c - π⁻¹.val * x (.inr (.inr ())) ∈ Ô E

/-- For some C, all n prime to N and all y with d_i y_{ij} integral away from n: L(ϱ_f(y)vac) is an
admissible combination (`IsAdmissibleComb`), of size ≤ 1 and denominator |Ô/β|^{(|X|+|μ|+2)|X'|}, of
the C·`translateSum`(ϱ_f(t)vac ⊗ ϱ_f(t')vac), βBart and βBart' integral away from n. -/
def IsAdmissibleEval (N : ℕ) [Fact N.Prime] (P : Finset (FinPlace E)) (β : Ô E) (L :
  𝒮 (V'.hom (flipSum V V'')) → _) (d : _ := selfOrConj β) := ∃ C : ℂ, ∀ n q, N.Coprime n →
  ∀ y ∈ weightedTranslations n (d ·.1), IsAdmissibleComb (fun t ↦ C • translateSum X X' P N μ
  (heisFinPart _ t.1 ⟨_, vacElem_mem_finitePart⟩ ⊗ₜ heisFinPart _ t.2 ⟨_, vacElem_mem_finitePart⟩))
  (translations _ n (star β) ×ˢ translations _ n (star β)) n (.card (((X ⊕ Unit) ⊕ μ ⊕ Unit) × X' →
  _ ⧸ Ideal.span {β})) q 1 (L (finHeisOp _ y (vacElem _)))

private lemma star_ite_equal {R T : Type*} [Semiring R] [StarRing R] [DecidableEq T]
    (i m : T) : star (if i = m then (1 : R) else 0) = if i = m then 1 else 0 := by
  split <;> first | exact star_one R | exact star_zero R

private lemma neighbour_adjustments {R : Type*} [CommRing R] [StarRing R] (π : Rˣ)
    (j c A : R) (idempotent : j * j = j) (disjoint : j * star j = 0)
    (norm : star c * c = -1) (scale : A = j * (π.val - 1) + star j * (star π⁻¹.val - 1)) :
    let l := c * j
    let ϖ := j + (1 - j) * π⁻¹.val
    ∀ a b : R,
      A * π⁻¹.val * (l * b + star j * a) - π⁻¹.val * (a + A * (a + l * b)) = -ϖ * a ∧
        star c * (A * π⁻¹.val * (l * b + star j * a)) -
          π⁻¹.val * (b + A * (a + l * b) * star l) = -ϖ * b := by
  intro l ϖ a b
  have off : A * (1 - star j) = j * (π.val - 1) := by
    have star_idempotent : star j * star j = star j := by
      simpa only [star_mul'] using congrArg star idempotent
    rw [scale]
    linear_combination -(π.val - 1) * disjoint - (star π⁻¹.val - 1) * star_idempotent
  have on : A * j = j * (π.val - 1) := by
    rw [scale]
    linear_combination (π.val - 1) * idempotent + (star π⁻¹.val - 1) * disjoint
  have source : π⁻¹.val * (A * star j - A - 1) = -ϖ := by
    dsimp only [ϖ]
    linear_combination -π⁻¹.val * off - j * π.inv_mul
  have target : π⁻¹.val * (-A * j - 1) = -ϖ := by
    dsimp only [ϖ]
    linear_combination -π⁻¹.val * on - j * π.inv_mul
  have coefficient_star : star l = star c * star j := star_mul' _ _
  have coefficient_norm : star c * l = -j := by
    change star c * (c * j) = _
    rw [← mul_assoc, norm, neg_one_mul]
  have coefficient_orthogonal : l * star l = 0 := by
    rw [coefficient_star]
    change (c * j) * (star c * star j) = 0
    rw [mul_mul_mul_comm, disjoint, mul_zero]
  constructor
  · rw [← source]
    ring
  · rw [← target]
    linear_combination A * π⁻¹.val *
      (b * coefficient_norm - a * coefficient_star - b * coefficient_orthogonal)

private lemma neighbour_scale_norm {R : Type*} [CommRing R] [StarRing R] (π : Rˣ)
    (j A : R) (square : j * j = j) (disjoint : j * star j = 0)
    (scale : A = j * (π.val - 1) + star j * (star π⁻¹.val - 1)) :
    star (1 + A) * (1 + A) = 1 := by
  have inverse {e u v : R} (he : e * e = e) (hu : u * v = 1) :
      (1 + e * (u - 1)) * (1 + e * (v - 1)) = 1 := by
    linear_combination (u - 1) * (v - 1) * he + e * hu
  have factor : 1 + A = (1 + j * (π.val - 1)) * (1 + star j * (star π⁻¹.val - 1)) := by
    rw [scale]
    linear_combination - (π.val - 1) * (star π⁻¹.val - 1) * disjoint
  have star_square : star j * star j = star j := by
    simpa only [star_mul'] using congrArg star square
  have star_inverse : star π.val * star π⁻¹.val = 1 := by
    rw [← star_mul', π.mul_inv, star_one]
  calc
    _ = ((1 + j * (π.val - 1)) * (1 + j * (π⁻¹.val - 1))) *
        ((1 + star j * (star π.val - 1)) * (1 + star j * (star π⁻¹.val - 1))) := by
      simp only [factor, star_add, star_sub, star_mul', star_one, star_star]
      ring
    _ = 1 := by rw [inverse square π.mul_inv, inverse star_square star_inverse, one_mul]

private lemma rank_one_unitary {R n : Type*} [CommRing R] [StarRing R] [Fintype n]
    [DecidableEq n] {ρ : n → R} {A : R} (unit_vector : star ρ ⬝ᵥ ρ = 1)
    (unit_scale : star (1 + A) * (1 + A) = 1) :
    (1 + A • vecMulVec ρ (star ρ))ᴴ * (1 + A • vecMulVec ρ (star ρ)) = 1 := by
  set Q := vecMulVec ρ (star ρ) with hQ
  have self_adjoint : Qᴴ = Q := by rw [hQ, conjTranspose_vecMulVec, star_star]
  have idempotent : Q * Q = Q := by rw [hQ, vecMulVec_mul_vecMulVec, unit_vector, one_smul]
  have coefficient : star A + A + star A * A = 0 := by grind [star_one]
  calc
    _ = 1 + (star A + A + star A * A) • Q := by
      simp [self_adjoint, add_mul, mul_add, smul_smul, idempotent, add_smul, add_assoc, mul_comm]
    _ = 1 := by simp only [coefficient, zero_smul, add_zero]

omit [WeilData E] in
private lemma diagonal_mulVec_mem_weightedTranslations {I : Type} [Fintype I]
    (g : Gf E I) (a d : I → 𝔸f E) (Q : ℕ)
    (matrix : g.val.val = diagonal a) (integral : ∀ i, d i * a i ∈ Ô E)
    {x : I → 𝔸f E} (hx : x ∈ weightedTranslations Q (d * a))
    (y : I → 𝔸f E) (hy : y ∈ stdLattice E I) :
    g *ᵥ (x + y) ∈ weightedTranslations Q d := by
  have hy' : y ∈ weightedTranslations Q (d * a) := fun i w _ ↦
    mem_Ô.1 (mul_mem (integral i) (hy i)) w
  have sum_mem : x + y ∈ weightedTranslations Q (d * a) := add_mem hx hy'
  change g.val.val *ᵥ (x + y) ∈ _
  rw [matrix]
  intro i w hw
  rw [Matrix.mulVec_diagonal]
  change v ((d i * (a i * (x i + y i))) w) ≤ 1
  rw [← mul_assoc]
  exact sum_mem i w hw

omit [WeilData E] in
private lemma diagonal_index_div_mem_integralAway {n : Type} [Fintype n]
    (κ : n → 𝔸f E) (β : Ô E) (g : Gf E n) (hg : g.val.val = diagonal κ)
    (hκ : ∀ i, star β.val * κ i ∈ Ô E) (Q : ℕ) :
    (Nat.card (n → Ô E ⧸ Ideal.span {β}) /
      ((stdLattice E n).comap g.val.val.mulVecLin).relIndex (stdLattice E n) : ℂ) ∈
      integralAway Q := by
  refine div_mem_integralAway (k := 0) (.trans (dvd_index_map _ (f := .mk' ((Ô E ∙ β).mkQ ⟨_,
    star_mem_Ô <| ·.property ·⟩) (by simp; tauto)) fun x hx i ↦ ?_)
        ((index_dvd_card _).mul_right _))
  obtain ⟨z, hz⟩ := (Ideal.Quotient.eq_zero_iff_dvd ..).1 congr($hx i)
  simpa [hg, mulVec_diagonal, mul_left_comm (κ _), mul_assoc,
    eq_star_of_eq_star congr($(hz).val).symm] using! mul_mem (hκ i) (star_mem_Ô z.property)

private lemma diagonal_finMultiplier_denominator {I : Type} [Fintype I]
    (κ : I → 𝔸f E) (β : Ô E) (g : Gf E I) (matrix : g.val.val = diagonal κ)
    (integral : ∀ i, star β.val * κ i ∈ Ô E) (Q : ℕ) :
    (Nat.card (I → Ô E ⧸ Ideal.span {β}) : ℂ) *
      ((1 : ℂ) / ‖finMultiplier g‖ ^ 2) ∈ integralAway Q := by
  rw [mul_one_div, ← Complex.ofReal_pow, norm_finMultiplier_sq, Complex.ofReal_natCast]
  exact diagonal_index_div_mem_integralAway κ β g matrix integral Q

private lemma exists_integral_residue {π : (𝔸f E)ˣ} {P : Finset (FinPlace E)}
    (hP : IsSplitLevel P N) (hq : IsSplitSquarefree P ↑N π)
    (integral_inverse : (1 - idem P) * π⁻¹.val ∈ Ô E) (integral_star : star π.val ∈ Ô E)
    (x : 𝔸f E) :
    let j : 𝔸f E := idem P
    let c : Ô E := normNegOne.val
    ∃ b : P → ZMod N, ∀ y : P → ZMod N,
      star j * (star π⁻¹.val * x + c.val * star (residueOverN y)) ∈ Ô E ↔
        star j * x ∈ Ô E ∧ b = y := by
  intro j c
  have norm : star c.val * c.val = -1 := star_normNegOne_mul_self (E := E)
  have disjoint : j * star j = 0 := idem_mul_star hP.disjoint_star
  have twist (w : 𝔸f E) : c.val * star w ∈ Ô E ↔ w ∈ Ô E := by
    refine ⟨fun h ↦ ?_, fun h ↦ mul_mem c.property (star_mem_Ô h)⟩
    have inverse : c.val * star (c.val * star w) = -w := by
      simp only [star_mul', star_star]
      linear_combination w * norm
    simpa only [inverse, neg_mem_iff] using mul_mem c.property (star_mem_Ô h)
  let z := c.val * π⁻¹.val * star x
  obtain ⟨b, residue⟩ := hP.exists_sub_residueOverN_mem_iff z
  refine ⟨b, fun y ↦ ?_⟩
  have difference : c.val * star (star j * (star π⁻¹.val * x + c.val * star (residueOverN y))) =
      j * (z - residueOverN y) := by
    simp only [z, star_mul', star_add, star_star]
    linear_combination j * residueOverN y * norm
  have scaled : j * ((N : 𝔸f E) * z) = star π.val * (c.val * star (star j * x)) := by
    have factorization : (N : 𝔸f E) = π.val * star π.val := by exact_mod_cast hq.1
    simp only [z, factorization, star_mul', star_star]
    linear_combination c.val * star π.val * star x * j * π.mul_inv
  have recovered : c.val * star (star j * x) =
      star ((1 - j) * π⁻¹.val) * (j * ((N : 𝔸f E) * z)) := by
    rw [scaled]
    simp only [star_sub, star_one, star_mul', star_star]
    have unit : star π⁻¹.val * star π.val = 1 := by
      rw [← star_mul', π.inv_mul, star_one]
    linear_combination c.val * star x * (-(1 - star j) * j * unit + disjoint)
  rw [← twist, difference, residue, ← twist (star j * x)]
  refine and_congr_left' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [recovered]
    exact mul_mem (star_mem_Ô integral_inverse) h
  · rw [scaled]
    exact mul_mem integral_star h

private lemma mask_neighbour_translation {R : Type*} [CommRing R] [StarRing R] (π : Rˣ)
    (j l A c v x e e' y : R) (j_squared : j * j = j) (disjoint : j * star j = 0)
    (hl : star j * l = 0) (hA : A = j * (π.val - 1) + star j * (star π⁻¹.val - 1)) :
    star j * (x + A * (e + l * e') * v + c * v * star y) =
      star j * x + v * (star j * (star π⁻¹.val * e + c * star y) - star j * e) := by
  have star_idempotent : star j * star j = star j := by
    simpa only [star_mul'] using congrArg star j_squared
  have scaled : star j * A = star j * (star π⁻¹.val - 1) := by
    rw [hA]
    linear_combination (π.val - 1) * disjoint + (star π⁻¹.val - 1) * star_idempotent
  linear_combination v * e * scaled + A * e' * v * hl

private lemma omega_projected_box_sum {α Y : Type} [Fintype α] [Fintype Y] {ε : α → ℤˣ}
    (Z : Space E α ε) {S : Set (FinPlace E)} (disjoint : S.IsConjDisjoint) (g : Gf E α)
    (supported : g ∈ Gf.supportedOn α S) (n : Y → α → 𝔸f E)
    (trivial : ∀ y, semichar (idem S * n y ·) = 1)
    (partition : (boxIndicator α S <| (g⁻¹ : Gf E α).val.val *ᵥ ·) =
      ∑ y, (boxIndicator α S <| · + n y)) :
    ∃ C : ℂ, ∀ f, Z.ω g (Z.projOn S f) =
      C • ∑ y, Z.finHeisOp (idem S * n y ·) (Z.projOn S f) := by
  refine ⟨starRingEnd ℂ (chiAdelic (detOn S g.val)), fun f ↦ ?_⟩
  nth_rw 1 [← name_boxIndicator disjoint, ω_name_on disjoint _ supported, partition]
  have idem_product : idem S.conjClosure * idem S = idem S := by
    ext
    simp +contextual [idem_apply]
  simp only [finHeisOp, trivial, one_smul, map_sum, _root_.sum_apply,
    ← IsSchwartzBruhat.schrodingerAct_idem disjoint,
    name_schrodingerAct_boxIndicator disjoint, smul_smul, idem_product]
  rfl

omit [WeilData E] in
private lemma boxIndicator_eq_sum_residue_shifts {T J Y : Type}
    [Fintype T] [Fintype J] [Fintype Y] {S : Set (FinPlace E)}
    (g : Gf E (T × J)) (n : (J → Y) → T × J → 𝔸f E) (e : T) (axis : T → Ô E)
    (axis_at_e : (axis e).val = 1) (row : (T × J → 𝔸f E) → J → Y → 𝔸f E)
    (residues : ∀ x i, ∃ b, ∀ y, row x i y ∈ Ô E ↔ idem S * x (e, i) ∈ Ô E ∧ b = y)
    (coordinate : ∀ (x : T × J → 𝔸f E) y i,
      idem S * ((g *ᵥ x) i + n y i) =
        idem S * x i + (axis i.1).val * (row x i.2 (y i.2) - idem S * x (e, i.2))) :
    (boxIndicator _ S <| (g⁻¹ : Gf E (T × J)).val.val *ᵥ ·) =
      ∑ y, (boxIndicator _ S <| · + n y) := by
  ext x
  obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 g.val.isUnit x
  choose b B using residues x
  have member (y : J → Y) : g *ᵥ x + n y ∈ integralBox _ S ↔
      x ∈ integralBox _ S ∧ b = y := by
    simp only [mem_integralBox, Pi.add_apply, coordinate]
    refine ⟨fun good ↦ ?_, fun ⟨hx, hy⟩ i ↦ ?_⟩
    · have row_mem i : row x i (y i) ∈ Ô E := by
        simpa only [axis_at_e, one_mul, Prod.fst, Prod.snd, add_sub_cancel] using good (e, i)
      have residue i := (B i (y i)).1 (row_mem i)
      exact ⟨fun i ↦ (add_mem_cancel_right
        (mul_mem (axis i.1).property (sub_mem (row_mem i.2) (residue i.2).1))).1 (good i),
        funext fun i ↦ (residue i).2⟩
    · exact add_mem (hx i) (mul_mem (axis i.1).property (sub_mem
        ((B i.2 (y i.2)).2 ⟨hx (e, i.2), congrFun hy i.2⟩) (hx (e, i.2))))
  simp [member, ite_and]

private lemma star_two_axis_entries {R I : Type*} [CommRing R] [StarRing R] [DecidableEq I]
    (e e' i : I) (l : R) :
    star ((if i = e then 1 else 0) + star l * (if i = e' then 1 else 0)) =
      (if e = i then 1 else 0) + l * (if e' = i then 1 else 0) := by
  rw [star_add, star_mul', star_star, star_ite_equal, star_ite_equal]
  simp only [eq_comm (a := e), eq_comm (a := e')]

private lemma masked_residue_on_right {R : Type*} [CommRing R] [StarRing R]
    (j c r : R) (square : j * j = j) (norm : star c * c = -1) (masked : j * r = r) :
    star j * (c * star (c * j) * star r) = -star r := by
  have star_masked : star j * star r = star r := by
    simpa only [star_mul'] using congrArg star masked
  have mask_square : star j * star j = star j := by
    simpa only [star_mul'] using congrArg star square
  calc
    _ = (star c * c) * (star j * star j) * star r := by rw [star_mul']; ring
    _ = _ := by rw [norm, mask_square, neg_one_mul, neg_mul, star_masked]

private lemma star_mask_fixed {R : Type*} [CommRing R] [StarRing R]
    {j δ : R} (fixed : j * δ = j) (norm : δ * star δ = 1) :
    δ * star j = star j := by
  have conjugate : star j * star δ = star j := by
    simpa only [star_mul'] using congrArg star fixed
  calc
    _ = δ * (star j * star δ) := congrArg (δ * ·) conjugate.symm
    _ = star j * (δ * star δ) := by ring
    _ = _ := by rw [norm, mul_one]

private lemma diagonal_kronecker_one {R I J : Type*} [Semiring R] [DecidableEq I] [DecidableEq J]
    (d : I → R) : diagonal d ⊗ₖ (1 : Matrix J J R) = diagonal fun i ↦ d i.1 := by
  apply Matrix.ext
  intro i j
  change (diagonal d) i.1 j.1 * (1 : Matrix J J R) i.2 j.2 = _
  by_cases left : i.1 = j.1 <;> by_cases right : i.2 = j.2 <;>
    simp only [diagonal_apply, Matrix.one_apply, Prod.ext_iff, left, right, true_and,
      false_and, and_false, ite_true, ite_false, mul_zero, mul_one]

private lemma supported_axis_norm {R I : Type*} [CommRing R] [StarRing R] [Fintype I]
    (axis : I → R) (e e' : I) (source : axis e = 1)
    (target : star (axis e') * axis e' = 0) (off_axis : ∀ i ≠ e, i ≠ e' → axis i = 0) :
    star axis ⬝ᵥ axis = 1 := by
  classical
  change (∑ i, star (axis i) * axis i) = 1
  rw [sum_eq_single e]
  · rw [source, star_one, one_mul]
  · intro i _ hi
    by_cases same : i = e'
    · simpa only [same] using target
    · rw [off_axis i hi same, mul_zero]
  · simp

private lemma neighbour_scale_formula {R : Type*} [CommRing R] [StarRing R] (π : Rˣ) (j : R) :
    star π⁻¹.val * (star π.val * (j * star (star π.val) - j - star j) + star j) =
      j * (π.val - 1) + star j * (star π⁻¹.val - 1) := by
  rw [star_star, mul_add, ← mul_assoc, ← star_mul', π.inv_mul, star_one, one_mul]
  ring

private abbrev NeighbourIndex (X X'' : Type) := (X ⊕ Unit) ⊕ X'' ⊕ Unit

include hP hG in
private lemma isAdmissibleEval_of_residue_shifts
    (hN : ∀ w : FinPlace E, (↑N : NumberField.RingOfIntegers E) ∈ w.asIdeal → v (β.val w) = 1)
    (g k : Gf E (NeighbourIndex X X'' × X'))
    (diagonal_k : k.val.val = diagonal (fun i : NeighbourIndex X X'' × X' ↦ κ i.1))
    (n : (X' → P → ZMod N) → NeighbourIndex X X'' × X' → 𝔸f E)
    (C : ℂ)
    (phase : ∀ {I : Type} [Fintype I] (p : I → 𝔸f E),
      semichar (star (idem (↑P : Set (FinPlace E))) * p ·) = 1)
    (left_shift : ∀ y, (fun q : X' × (X ⊕ Unit) ↦
      normNegOne.val.val * (idem (↑P : Set (FinPlace E)) * star (n y (.inl q.2, q.1)))) =
      fun p ↦ if p.2.isRight then -residueOverN (y p.1) else 0)
    (right_shift : ∀ y, (fun q : (X'' ⊕ Unit) × X' ↦
      star (idem (↑P : Set (FinPlace E))) * n y (.inr q.1, q.2)) =
      fun p ↦ if p.1.isRight then -star (residueOverN (y p.2)) else 0)
    (H : let S := star ⁻¹' (↑P : Set (FinPlace E))
         let Z := (stdSpace E X').hom (flipSum (stdSpace E (X ⊕ Unit)) (stdSpace E (X'' ⊕ Unit)))
         ∀ f, Z.ω g (Z.projOn S f) =
           C • ∑ y, Z.finHeisOp (star (idem (↑P : Set (FinPlace E))) * n y ·) (Z.projOn S f)) :
    IsAdmissibleEval N P β (arrowTensor.leftInverse <| ω _ (1, g * k) ·) (selfOrConj β * κ) := by
  let T := NeighbourIndex X X''
  let S := star ⁻¹' (↑P : Set (FinPlace E))
  let Z := (stdSpace E X').hom (flipSum (stdSpace E (X ⊕ Unit)) (stdSpace E (X'' ⊕ Unit)))
  let c : Ô E := normNegOne.val
  have denominator (Q : ℕ) := diagonal_finMultiplier_denominator
    (fun i : T × X' ↦ κ i.1) β k diagonal_k (fun i ↦ (hG i.1).1) Q
  simp only [← Prod.one_mk_mul_one_mk, map_mul]
  refine ⟨finMultiplier k * C, ?_⟩
  intro Q condition o x hx
  let weighting (i : T × X') : 𝔸f E := selfOrConj β i.1
  let scalingFactor (i : T × X') : 𝔸f E := κ i.1
  have combination := isAdmissibleComb_weil_vacElem Z
    (p := condition) (x := x) (g := k) (c := 1) (C := finMultiplier k) (one_mul _)
    (diagonal_mulVec_mem_weightedTranslations k scalingFactor weighting Q diagonal_k
      (fun i ↦ (hG i.1).2) hx) (denominator Q) (by simp)
  have mapped := combination.map (arrowTensor.leftInverse ∘ₗ (Z.ω g).toLinearMap)
  refine mapped.of_eq_isOfFinOrder_smul fun p hp ↦
    ⟨semichar (fun (a, b) ↦ p (.inl b, a)) ^ 2, (isOfFinOrder_ψf _).pow, ⟨_, _⟩,
      ⟨star_mem_weightedTranslations c.property hp fun q ↦ (.inl q.2, q.1), fun q ↦ hp (.inr q.1,
      q.2)⟩,
      ?_⟩
  erw [← leftInverse_arrowTensor (_ • _)]
  have projection : Z.projOn S (Z.finHeisOp p Z.vacElem) = Z.finHeisOp p Z.vacElem := by
    have member : p ∈ integralBox _ S.conjClosure := by
      rw [mem_integralBox]
      intro i
      rw [idem_mul_mem_Ô]
      intro w hw
      have hlevel : (↑N : NumberField.RingOfIntegers E) ∈ w.asIdeal := by
        apply (hP.natCast_mem_iff (w := w)).2
        simpa [S, star_star, or_comm] using hw
      have opposite : (↑N : NumberField.RingOfIntegers E) ∈ (star w).asIdeal := by
        rw [hP.natCast_mem_iff] at hlevel ⊢
        simpa only [star_star, or_comm] using hlevel
      have norm : v (weighting i w) = 1 := by
        change v (selfOrConj β i.1 w) = 1
        by_cases left : i.1.isLeft = true
        · simpa only [selfOrConj, left, ite_true] using hN w hlevel
        · rw [selfOrConj, ite_eq_right left, v_star_apply]
          exact hN (star w) opposite
      have weighted := hp i w (w.isPrime.notMem_of_isCoprime_of_mem o.cast hlevel)
      change v ((weighting i * p i) w) ≤ 1 at weighted
      simpa only [finAdele_mul_apply, map_mul, norm, one_mul] using weighted
    rw [Z.projOn_finHeisOp (by simp), boxIndicator, ite_eq_left member, one_smul]
  have action := H (Z.finHeisOp p Z.vacElem)
  rw [projection] at action
  change arrowTensor.leftInverse (Z.ω g (finMultiplier k • Z.finHeisOp p Z.vacElem)) = _
  rw [map_smul, action]
  simp only [arrowTensor, smul_sum, smul_smul, map_sum, map_smul, translateSum, LinearMap.coe_sum,
    Finset.sum_apply, TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply,
    Submodule.subtype_apply, heisFinPart_apply_coe, TensorProduct.lift.tmul,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]
  simp only [← arrowProduct_vacElem, finHeisOp_arrowProduct, map_smul, phase, one_pow, star_mul',
    star_star, one_smul, smul_smul, mul_comm (_ * C), Z]
  congr! 7
  · exact left_shift _
  · exact congrFun (right_shift _) _

attribute [local push_cast] Pi.add_apply star_add star_mul' star_natCast star_one star_star
  star_sub in
include hN hP hq h1 hG hκ in
/-- Let N = ππBar along P, δδBar = 1, δ = 1 and β a unit above N, κ_b ∈ {1, δ} with
βκ, βBarκ integral as in hG. Some unitary k = diag(κ)γ ⊗ 1 has γ = 1, b = 0 off P ∪ PBar,
each (b_j, column j of
γ) in `IsNeighbourVector`, and ω(1,k) followed by the left inverse of `arrowTensor`
satisfies `IsAdmissibleEval` for β, κ. -/
lemma exists_isAdmissibleEval_std : ∃ k : Gf E (_ × X'), ∃ γ, ∃ b : _ → _, k.val.val =
  (diagonal κ * γ) ⊗ₖ 1 ∧ (∀ w, ¬(w ∈ P ∨ star w ∈ P) → ∀ j, evalAt w (b j) = 0 ∧ ∀ i,
  evalAt w (γ i j) = ite (i = j) 1 0) ∧ (∀ j, IsNeighbourVector π δ (b j) (γ · j)) ∧
  IsAdmissibleEval N P β (arrowTensor.leftInverse <| ω _ (1, k) ·) (selfOrConj β * κ) := by
  let j : Ô E := ⟨_, idem_mem_Ô P⟩; let S := star ⁻¹' SetLike.coe P; have K :=
    hP.disjoint_star.preimage star
  have b : (j.val * j, j * δ, π.val * π⁻¹) = (j.val, j.val, 1) := by
    simp_all [j, DFunLike.ext_iff (F := 𝔸f E), idem_apply, hP.natCast_mem_iff]
  let inverseAway : Ô E := ⟨(1 - j) * π⁻¹, by
    simp +contextual [j, ← idem_compl, idem_mul_mem_Ô, v_inv, hq.2]⟩
  let ϖ := j + inverseAway
  let p : Ô E := ⟨star π, by
    simp only [mem_Ô, finAdele_star_apply, v_conjLoc, hq.2, Int.reduceNeg]
    intro w
    split <;> tauto⟩
  let c : Ô E := normNegOne.val; let l := c * j; let d := p * (j * star p - j - star j) + star j
  have a := congr(($b, $(idem_mul_star hP.disjoint_star), $h1, $(hq.1), $(star_normNegOne_mul_self
    (E := E)), star $b))
  push_cast [Prod.star_def] at a
  let T := (X ⊕ Unit) ⊕ X'' ⊕ Unit
  have k_norm (i : T) : star (κ i) * κ i = 1 := by
    rcases hκ i with hi | hi
    · rw [hi, star_one, one_mul]
    · rw [hi, mul_comm]
      exact h1
  let k : Gf E T := U.of isUnit_one (diagonal κ) (by
    rw [Matrix.mul_one, diagonal_conjTranspose, diagonal_mul_diagonal]
    simp only [Pi.star_apply, k_norm, diagonal_one])
  let e : T := .inl (.inr ()); let e' : T := .inr (.inr ())
  let A := star π⁻¹.val * d
  let θ (i m : T) : Ô E := ⟨ite (i = m) 1 0, by simp [ite_mem]⟩
  let ρ i := θ i e + star l * θ i e'
  have entry_star (m : T) : star (ρ m).val = ↑(θ e m) + l.val * ↑(θ e' m) :=
    star_two_axis_entries e e' m l.val
  let n (y : X' → P → ZMod N) (i : _ × _) := c * ρ i.1 * star (residueOverN (y i.2))
  have j_squared : j.val * j.val = j.val := congr(($b).1)
  have disjoint : j.val * star j.val = 0 := idem_mul_star hP.disjoint_star
  have A_explicit : A = j.val * (π.val - 1) + star j.val * (star π⁻¹.val - 1) :=
    neighbour_scale_formula π j.val
  have different : e ≠ e' := Sum.inl_ne_inr
  have theta_self (i : T) : (θ i i).val = 1 := ite_eq_left rfl
  have theta_other {i m : T} (h : i ≠ m) : (θ i m).val = 0 := ite_eq_right h
  have source_axis : (ρ e).val = 1 := by
    change (θ e e).val + star l.val * (θ e e').val = 1
    rw [theta_self, theta_other different, mul_zero, add_zero]
  have target_axis : (ρ e').val = star l.val := by
    change (θ e' e).val + star l.val * (θ e' e').val = star l.val
    rw [theta_other different.symm, theta_self, mul_one, zero_add]
  let axis (i : T) : 𝔸f E := (ρ i).val
  have axis_zero (i : T) (hi : i ≠ e) (hi' : i ≠ e') : (ρ i).val = 0 := by
    change (θ i e).val + star l.val * (θ i e').val = 0
    rw [theta_other hi, theta_other hi', mul_zero, add_zero]
  have axis_norm : star axis ⬝ᵥ axis = 1 := by
    refine supported_axis_norm axis e e' source_axis ?_ axis_zero
    change star (ρ e').val * (ρ e').val = 0
    rw [target_axis, star_star]
    change (c.val * j.val) * star (c.val * j.val) = 0
    rw [star_mul', mul_mul_mul_comm, disjoint, mul_zero]
  have scale_norm : star (1 + A) * (1 + A) = 1 :=
    neighbour_scale_norm π j.val A j_squared disjoint A_explicit
  let γ := U.of isUnit_one (1 + A • vecMulVec axis (star axis)) (by
    rw [mul_one]
    exact rank_one_unitary axis_norm scale_norm)
  have q : γ.val.val = of fun i m ↦ θ i m + A * (θ e m + l * θ e' m) * ρ i := by
    apply Matrix.ext
    intro i m
    change (1 + A • vecMulVec axis (star axis)) i m = _
    simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, axis,
      entry_star, Matrix.one_apply, smul_eq_mul, Matrix.of_apply]
    change _ + A * ((ρ i).val * _) = (if i = m then 1 else 0) + A * _ * _
    ring
  have hv x i : (γ *ᵥ x) i = x i + A * (x e + l * x e') * ρ i := by
    simp [entrywise, q, θ, T, add_mul, mul_add]; ring
  let h : Gf E T →* Gf E (_ × X') := (U.kron (one_mul 1) (by simp)).comp (.inr ..)
  have kron (u : Gf E T) : (h u).val.val = u.val.val ⊗ₖ (1 : Matrix X' X' (𝔸f E)) := by simp [h]
  have kv (u : Gf E T) (x : T × X' → 𝔸f E) (i : T × X') :
      ((h u).val.val *ᵥ x) i = (u.val.val *ᵥ (x ⟨·, i.2⟩)) i.1 := by
    rw [kron]
    simp [entrywise, Fintype.sum_prod_type]
  have move (x : T × X' → 𝔸f E) (i : T × X') : ((h γ).val.val *ᵥ x) i = x i + A *
      (x (e, i.2) + l * x (e', i.2)) * ρ i.1 := (kv γ x i).trans (hv (x ⟨·, i.2⟩) i.1)
  have O {x} (y : Ô E) (e : x = y.val) : x ∈ Ô E := e ▸ y.property
  let Z := (stdSpace E X').hom (flipSum (stdSpace E (X ⊕ Unit)) (stdSpace E (X'' ⊕ Unit)))
  have s {ι : Type} [Fintype ι] (v : ι → _) : semichar (star j.val * v ·) = 1 := by
    simp [semichar, entrywise, j, mul_mul_mul_comm _ (star _), idem_mul_star hP.disjoint_star]
  let b₁ m := A * π⁻¹ * (l * θ e' m + star j * θ e m)
  have jd : j.val * δ = j.val := congr(($b).2.1)
  have delta_j : δ * j.val = j.val := by rw [mul_comm, jd]
  have delta_star_j : δ * star j.val = star j.val := star_mask_fixed jd h1
  have delta_scale : δ * A = A := by
    rw [A_explicit]
    linear_combination (π.val - 1) * delta_j + (star π⁻¹.val - 1) * delta_star_j
  have scaling (i : T) : κ i * A = A := by
    rcases hκ i with hi | hi
    · simp [hi]
    · rw [hi, delta_scale]
  have commuting : γ.val.val * diagonal κ = diagonal κ * γ.val.val := by
    apply Matrix.ext
    intro i m
    rw [mul_diagonal, diagonal_mul]
    by_cases same : i = m
    · subst m
      exact mul_comm _ _
    rw [q, Matrix.of_apply, theta_other same, zero_add]
    linear_combination (θ e m + l * θ e' m : 𝔸f E) * (ρ i).val * (scaling m - scaling i)
  have product : (h (γ * k)).val.val = (diagonal κ * γ.val.val) ⊗ₖ 1 := by
    rw [kron]
    congr 1
  have support w (outside : ¬(w ∈ P ∨ star w ∈ P)) i : evalAt w (b₁ i) = 0 ∧
      ∀ j, evalAt w (γ.val.val j i) = ite (j = i) 1 0 := by
    have zero_A : evalAt w A = 0 := by
      rw [A_explicit]
      simp [j, star_idem, (not_or.1 outside).1, (not_or.1 outside).2]
    constructor
    · simp only [b₁, map_mul, zero_A, zero_mul]
    · intro j
      simp only [q, of_apply, map_add, map_mul, zero_A, zero_mul, add_zero, θ,
        apply_ite (evalAt w), map_one, map_zero]
  have column (i m : T) : γ.val.val i m = θ i m + A * star (ρ m).val * ρ i := by
    simp only [q, of_apply, entry_star]
  have cancel_A : p.val * A = d.val := by
    change star π.val * (star π⁻¹.val * d.val) = d.val
    rw [← mul_assoc, ← star_mul', π.mul_inv]
    simp
  have adjust := neighbour_adjustments π j.val c.val A j_squared disjoint
    (star_normNegOne_mul_self (E := E)) A_explicit
  have neighbour m : IsNeighbourVector π δ (b₁ m) (γ.val.val · m) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · calc
        δ * b₁ m = A * π⁻¹.val * (c.val * (δ * j.val) * ↑(θ e' m) + (δ * star j.val) *
            ↑(θ e m)) := by
          change δ * (A * π⁻¹.val * ((c.val * j.val) * ↑(θ e' m) + star j.val * ↑(θ e m))) = _
          ring
        _ = _ := by rw [delta_j, delta_star_j]; rfl
    · intro i he he'
      have no_e : i ≠ e := he
      have no_e' : i ≠ e' := he'
      simpa only [column, axis_zero i no_e no_e', mul_zero, add_zero] using (θ i m).property
    · intro i
      have equation : p.val * γ.val.val i m =
          ((p * θ i m + d * star (ρ m) * ρ i : Ô E) : 𝔸f E) := by
        rw [column, mul_add, ← mul_assoc p.val, ← mul_assoc p.val, cancel_A]
        rfl
      exact O _ equation
    · refine O (-ϖ * θ e m) ?_
      change b₁ m - π⁻¹.val * γ.val.val e m = _
      rw [column, source_axis, entry_star, mul_one]
      exact (adjust (θ e m).val (θ e' m).val).1
    · refine O (-ϖ * θ e' m) ?_
      change star c.val * b₁ m - π⁻¹.val * γ.val.val e' m = _
      rw [column, target_axis, entry_star]
      exact (adjust (θ e m).val (θ e' m).val).2
  refine ⟨h (γ * k), γ.val.val, b₁, product, support, neighbour, ?_⟩
  have supported : h γ ∈ Gf.supportedOn (T × X') S := Gf.mem_supportedOn.2 fun w a b ↦ by
    ext
    simp [Gf.atPlace, h, support w (not_or.2 ⟨star_star w ▸ b, a⟩), ← ite_and, and_comm,
      Prod.ext_iff, apply_ite (evalAt w)]
  have equiv_idem : idem S = star j.val := by simp [S, j, star_idem]
  have masked_l : star j.val * l.val = 0 := by
    change star j.val * (c.val * j.val) = 0
    linear_combination c.val * disjoint
  have partition : (boxIndicator _ S <| ((h γ)⁻¹ : Gf E (T × X')).val.val *ᵥ ·) =
      ∑ y, (boxIndicator _ S <| · + n y) := by
    let row (x : T × X' → 𝔸f E) (i : X') (y : P → ZMod N) :=
      star j.val * (star π⁻¹.val * x (e, i) + c.val * star (residueOverN y))
    refine boxIndicator_eq_sum_residue_shifts (h γ) n e ρ source_axis row ?_ ?_
    · intro x i
      rw [equiv_idem]
      exact exists_integral_residue hP hq inverseAway.property p.property (x (e, i))
    · intro x y i
      rw [equiv_idem, move]
      exact mask_neighbour_translation π j.val l.val A c.val (ρ i.1).val (x i) (x (e, i.2))
        (x (e', i.2)) (residueOverN (y i.2)) j_squared disjoint masked_l A_explicit
  obtain ⟨C, H⟩ := omega_projected_box_sum Z K (h γ) supported n
    (fun y ↦ equiv_idem.symm ▸ s (n y)) partition
  rw [equiv_idem] at H
  have diagonal_k : (h k).val.val = diagonal (fun i : T × X' ↦ κ i.1) :=
    (kron k).trans (diagonal_kronecker_one κ)
  rw [map_mul]
  refine isAdmissibleEval_of_residue_shifts κ hP hG (fun w hw ↦ (hN w hw).2) (h γ) (h k)
    diagonal_k n C s ?_ ?_ H
  · intro y
    simp +zetaDelta only [star_mul', Subring.coe_add, Subring.coe_mul, coe_star_Ô, mul_ite, mul_one,
      mul_zero, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero, ite_mul, zero_mul,
      apply_ite star, star_star, star_zero]
    clear * - a
    grind [star_mul', idem_mul_residueOverN]
  · intro y
    funext i
    rcases i with ⟨i | ⟨⟩, b⟩
    · change star j.val * (c.val * (ρ (.inr (.inl i))).val * star (residueOverN (y b))) = 0
      rw [axis_zero _ Sum.inr_ne_inl (fun eq ↦ Sum.inl_ne_inr (Sum.inr.inj eq)),
        mul_zero, zero_mul, mul_zero]
    change star j.val * (c.val * (ρ e').val * star (residueOverN (y b))) = _
    rw [target_axis]
    exact masked_residue_on_right j.val c.val (residueOverN (y b)) j_squared
      (star_normNegOne_mul_self (E := E)) (idem_mul_residueOverN (y b))

omit [Fintype X] [Fintype X'] [Fintype μ] [Fact N.Prime] in
private lemma conjTranspose_stackedTFin {j : Type}
    (C : Matrix (ι ⊕ ι'') j (𝔸f E)) :
    let J := inclMatrix (𝔸f E) (Y'.indexEquiv ∘ Sum.inl)
    (C ⊗ₖ (Jᵀ * V'.xFin.val)ᵀ)ᴴ *ᵥ stackedTFin Y Y' Y'' = 0 := by
  intro J
  have adjoint_selector : Jᵀᴴ = J := by
    apply Matrix.ext
    intro a b
    simp [J, inclMatrix, Matrix.one_apply, apply_ite star, eq_comm]
  have gram_selector : (V'.J.map (algebraMap E (𝔸f E))) * J = J := by
    change _ * inclMatrix (𝔸f E) _ = inclMatrix (𝔸f E) _
    rw [mul_inclMatrix]
    apply Matrix.ext
    intro a b
    obtain ⟨a, rfl⟩ := Y'.indexEquiv.surjective a
    cases a <;> simp [Y'.gram_eq, gradedGram, inclMatrix, Matrix.one_apply]
  have adjoint : (Jᵀ * V'.xFin.val)ᴴ = V'.xFin⁻¹.val * J := by
    rw [conjTranspose_mul, adjoint_selector, coe_units_inv, inv_eq_left_inv V'.gram_xFin,
      Matrix.mul_assoc, gram_selector]
  have vanishes : (stackedT Y Y' Y'').map Prod.snd * J = 0 := by
    simp [J, mul_inclMatrix, entrywise, stackedT, Y.formAdjoint_apply Y', stringMap,
      stringReversal, reindex_equiv Y.indexEquiv, reindex_equiv Y''.indexEquiv]
  delta stackedTFin
  erw [conjTranspose_kronecker, finCoord_homAtPoint, kronecker_mulVec_eq_matToVec _ _ᴴ]
  simp [↓vecToMat_matToVec, Matrix.mul_assoc, adjoint, vanishes]

include hL' hN hP hq h1 hG hκ hδ in
/-- In the setting of `exists_isAdmissibleEval_std`, with Y' of lattice `Grading.SpansLattice` a π u
and δ = (αBar/α)(a/ā): if the embedding of X⁻ ⊕ X'' respects the weights (hA) and maps scaled
`IsNeighbourVector` vectors into the lattices of V, V'' (hM), then `ArrowPair.finEval` satisfies
`IsAdmissibleEval` for β and κ = 1. -/
lemma isAdmissibleEval_finEval (D : ArrowPair _ q Y Y' Y'') (hA : ∀ i b, D.zeroPart.incl i
  (.inr b) = 0 ∨ ∀ w, v (selfOrConj β i w) = v ((selfOrConj β b * κ b) w)) (hM : ∀ s t,
  s * (divStar a).val = star normNegOne.val.val * δ ∧ t * s = 1 → ∀ x c, IsNeighbourVector π δ c x →
  ∀ v,
  v = D.zeroPart.incl.map (↑) *ᵥ ((0 ⊕ᵥ fun _ ↦ s * u * c) ⊕ᵥ ((fun _ ↦ s) ⊕ᵥ 1) * κ * x) → ∀ i,
  Sum.elim (V.xFin⁻¹.val *ᵥ t • v ∘ .inl) (V''.xFin⁻¹.val *ᵥ v ∘ .inr) i ∈ Ô E) :
  IsAdmissibleEval N P β D.finEval := by
  choose k γ b hk hγ hf C H using
    exists_isAdmissibleEval_std (X' := X' ⊕ Unit) κ δ hN hP hq h1 hG hκ
  let f := algebraMap E (𝔸f E)
  let S := removePlanes q (flipSum (stdSpace E (X ⊕ Unit)) (stdSpace E (X'' ⊕ Unit)))
  let s := (star (flipIdele normNegOne 1)).map (snd _ (𝔸f E)).toMonoidHom; let J :=
    inclMatrix (𝔸f E) (Y'.indexEquiv ∘ .inl)
  have xV : (flipSum V V'').xFin⁻¹.val =
      fromBlocks (s⁻¹.val • V.xFin⁻¹.val) 0 0 V''.xFin⁻¹.val := by
    simp [s, xFin, sum, flipSpace, ← map_inv, ← smul_eq_mul_diagonal, entrywise]
  let c := of fun (_ : q) l ↦ s.val * u * b l
  let M := (of fun j ↦ (0 : q → _) ⊕ᵥ (c · j) ⊕ᵥ ((fun _ ↦ s.val) ⊕ᵥ 1) * κ * (γ · j))ᵀ
  have hK : M = S.i.map f * ((flipSum (stdSpace ..) (stdSpace ..)).xFin.val * (diagonal κ * γ)) +
    S.k.map f * c := by
    simp [entrywise, M, S, removePlanes, s, xFin, sum, flipSpace, ← mul_assoc, diagonal_apply,
      Function.swap]
  let B := ((flipSum V V'').xFin⁻¹.val * (D.zeroPart.incl.map f * M)) ⊗ₖ (Jᵀ * V'.xFin.val)ᵀ
  have hB i j : B i j ∈ Ô E := hL'.elim fun k ⟨h, e⟩ ↦ by
    refine mul_mem (?_ : (_ *ᵥ _) _ ∈ _) (by cases j.2 <;> simp [e, gradedLatticeBasis, J,
      entrywise, inclMatrix, reindex_equiv Y'.indexEquiv, show ¬Odd m' by grind [D.string_spec],
      mem_intGL.1 h])
    simp only [xV, fromBlocks_mulVec, smul_mulVec, ↓← mulVec_smul, zero_mulVec, add_zero, zero_add]
    apply hM _ _
      ⟨by simp [s, val_flipIdele, ← hδ, mul_assoc], s.inv_mul⟩ _ _ (hf _) _ rfl
  choose C₃ ζ hζ R using zeroTermFin_finHeisOp_vacElem D.splitting k (fromRows 0 (c ⊗ₖ 1)) (by
    simp [Splitting.iAdelic, Splitting.kAdelic, Space.ratMap, ArrowPair.splitting, Splitting.comp,
      Splitting.homTarget, hom, GradeZeroPart.splitting, ArrowPair.homZeroPart, GradeZeroPart.hom,
      ← coe_snd, ← coe_comp, *, B, S, J, inclMatrix, xFin, f, toAdele, ← map_inv, add_kronecker,
      ← submatrix_map, Matrix.mul_assoc, Matrix.mul_add, map_kronecker, ↓transpose_mul]) hB
  have τ : Bᴴ *ᵥ stackedTFin Y Y' Y'' = 0 := conjTranspose_stackedTFin _
  refine ⟨C₃ * C, fun n r hS y hy ↦ ?_⟩
  simp only [mul_smul, ArrowPair.finEval, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply, finHeisOp_finHeisOp,
    map_smul, R, mulVec_add, τ, zero_add]
  refine .smul_of_eq_zero_or_isOfFinOrder (.smul_of_eq_zero_or_isOfFinOrder
    ((H n r hS _ (mulVec_mem_weightedTranslations hB hy fun i j u h ↦ ?_)).map (C₃ • .id))
    (hζ _)) (.inr (isOfFinOrder_ψf (E := E) _))
  refine mul_eq_zero_of_left ((map_sum (evalAt _) ..).trans (sum_eq_zero fun l _ ↦ (hA l j.1).elim
    (fun e ↦ mul_eq_zero_of_right _ ((map_sum (evalAt _) ..).trans (sum_eq_zero ?_))) fun e ↦ ?_)) _
  · simp [M, c, e, Function.swap, -evalAt_apply, -mul_eq_zero, hγ (star u) fun a ↦ h (by
      simp [or_comm, ← hP.natCast_mem_iff] at a
      cases hκ j.1 <;> simp [selfOrConj, apply_ite, ite_apply, *])]
  obtain ⟨_ | _, _⟩ := i <;> cases l <;> first | cases h (e u) | simp [xV]

end GRH

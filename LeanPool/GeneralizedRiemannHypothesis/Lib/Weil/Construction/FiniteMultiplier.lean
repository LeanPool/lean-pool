/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Unramified.HeckeGL
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.Witt.SpaceOperations
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Construction.FiniteVacuum

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Finite multiplier of the splitting through saturating matrices; multiplicativity, phase,
lattice index. -/

@[expose] public section

namespace GRH

noncomputable section


section

variable {E ι κ B B' : Type*} [Ring B] [Ring B'] (S : Subring B) (g u : Bˣ)

/-- For a subring S and units g, u of a ring: u and gu lie in S and lu + m·gu = 1 for some l, m
in S. For matrices this says uΛ = Λ ∩ g⁻¹Λ. -/
def Sat := ↑u ∈ S ∧ g.val * u ∈ S ∧ ∃ l ∈ S, ∃ m ∈ S, u⁻¹ = l + m * g

variable {S g u}
attribute [local simp] Sat add_mul mul_assoc Circle.norm_coe RingHom.map_det le_iff_mem_imp_mem

lemma Sat.inv_mul_mem x p : Sat S g u → x ∈ S ∧ g * x ∈ S ∧ p → u⁻¹ * x ∈ S := by aesop

lemma Sat.map_of_le_comap (h : Sat S g u) (f : B →+* B') {S'} : S ≤ .comap f S' → Sat S' (g.map f)
    (u.map f) := by simp_all; grind

lemma Sat.of_mem : ↑g ∈ S → Sat S g 1 := by aesop

open MeasureTheory Matrix ComplexConjugate NumberField GeneralLinearGroup WeilData stdLattice Valued
  GRH.Sat
variable [Field E] [NumberField E] [Fintype ι] [Fintype κ] {g u b b' k k' : GL ι (𝔸f E)} (w :
  FinPlace E)

@[local simp] lemma mem_subring_matrix_iff {x} : x ∈ S.matrix ↔ ∀ i j : ι, x i j ∈ S := .rfl

lemma ideleAbs_locFullIdele x : ideleAbs (locFullIdele w x) = ‖x.val‖ := finIdeleAbs_locIdele x

variable {w} (g)

/-- Every invertible matrix g over the finite adeles has an invertible u related to it by
`Sat` over integral matrices, the relation expressing uÔ^ι = Ô^ι ∩ g⁻¹Ô^ι. -/
lemma Sat.exists_saturating : ∃ u, Sat (Ô E).matrix g u :=
  (isValuationPair_Ohat.exists_isPrimitiveMatrix_mul (X := (diagonal 1).fromRows
  g.val) ⟨fromCols 1 0, by simp⟩).imp fun u ⟨_, _, L, _⟩ ↦ by use ?_, ?_, L.toCols₁, ?_, L.toCols₂,
  ?_, (u.inv_eq_of_mul_eq_one_left ?_) <;> simp_all [IsIntMatrix, ← fromCols_mul_fromRows]

/-- For g in GL_ι(𝔸_f), a chosen u in GL_ι(𝔸_f) with u and gu integral and u⁻¹ = l + mg for some
integral matrices l, m (`Sat`). -/
def saturatingElem := (nonempty_subtype.2 (Sat.exists_saturating g)).some

lemma Sat.map_evalAt (h : Sat (Ô E).matrix b u) w : Sat (LocInt w).matrix (b.map (evalAt w))
    (u.map (evalAt w)) := h.map_of_le_comap (evalAt w).mapMatrix (by simp_intro _ _ [Ô])

end

attribute [local simp] Sat add_mul mul_assoc Circle.norm_coe RingHom.map_det le_iff_mem_imp_mem

open MeasureTheory Matrix ComplexConjugate NumberField GeneralLinearGroup WeilData stdLattice Valued
  GRH.Sat

attribute [local simp] mem_subring_matrix_iff

variable {E ι κ B : Type*} [Ring B] {S : Subring B} [Field E] [CMType E] [Fintype ι] [Fintype κ]
  (g : GL ι (𝔸f E)) {u b b' k k' : GL ι (𝔸f E)} {w : FinPlace E} [WeilData E]

/-- The homomorphism x ↦ υ(x)|x|^(−1/2) from the ideles of E to ℂ, with υ the splitting
character and |x| the idele norm. -/
@[local simp] def chiAdelic : (𝔸 E)ˣ →* ℂ :=
  ⟨⟨fun x ↦ υ.val x * (↑√(ideleAbs x))⁻¹, by simp⟩, by simp [field]⟩

/-- The character x ↦ υ(x)|x|^(−1/2) of the finite ideles of E, x being extended by 1 at
infinity. -/
def chiFin := chiAdelic (E := E).comp finIdeleIncl

lemma chiFin_congr {x y : (𝔸f E)ˣ} (h : ∀ w, v (x.val w) = v (y.val w)) : chiFin x = chiFin y := by
  simp_all [chiFin, upsilon_eq_prod_mul_of_v_eq y, ideleAbs, FinitePlace.norm_def]

/-- For g in GL_n(𝔸_f), Δ_f(g) = υ(det λ)|det λ|^(−1/2), λ a chosen invertible matrix with λ, gλ
integral and lλ + m·gλ = 1, l, m integral. -/
def glMultiplier := chiFin (det (saturatingElem g).val)

omit [WeilData E] in
/-- Let u be the matrix chosen by `Sat.exists_saturating` with uÔⁿ = Ôⁿ ∩ b⁻¹Ôⁿ. If y satisfies
`Sat` over O_w for the component of b at w, then det u at w and det y have the same
valuation. -/
lemma Sat.v_det_saturatingElem {x y} (e : b.map (evalAt w) = x) (h : Sat (LocInt w).matrix x y) :
    v ((saturatingElem b).val.val.det w) = v y.val.det := have s := e ▸
        (saturatingElem b).property.map_evalAt w
             eq_of_inv_mul_eq_one (by simpa [← evalAt_apply] using (mem_intGL_iff_det.1
               (mem_intGL (g := _ * _).2 ⟨s.inv_mul_mem _ _ h, h.inv_mul_mem _ _ s⟩)).2)

/-- Let b, u be in GL_n(𝔸_f) with u and bu integral and lu + mbu = 1 for some integral matrices
l, m. Then Δ_f(b) = χ_f(det u). -/
lemma Sat.glMultiplier_eq (h : Sat (Ô E).matrix b u) : glMultiplier b = chiFin u.det :=
  chiFin_congr (by simpa [← evalAt_apply] using (h.map_evalAt · |>.v_det_saturatingElem rfl))

/-- For an invertible matrix g over the finite adeles, Δ_f(g⁻¹) = υ(det g)|det g|^(−1/2) Δ_f(g). -/
lemma glMultiplier_inv : glMultiplier g⁻¹ = chiFin g.det * glMultiplier g := by
  erw [← map_mul, ← map_mul, glMultiplier_eq]
  simp [-mem_subring_matrix_iff, -coe_units_inv, Units.mul_inv_eq_iff_eq_mul]; grind [Sat]

private lemma chiFin_det_of_integral (hk : k ∈ intGL ι (Ô E)) : chiFin k.det = 1 := by
  refine (chiFin_congr fun w ↦ ?_).trans chiFin.map_one
  simpa [← evalAt_apply, RingHom.map_det] using (mem_intGL_iff_det.1 (mem_intGL_Ô.1 hk w)).2

lemma glMultiplier_mul_of_mem (h : k ∈ intGL ι (Ô E)) (hk' : k' ∈ intGL ι (Ô E)) :
    glMultiplier (k * g * k') = glMultiplier g := by
  obtain ⟨u, original⟩ := Sat.exists_saturating g
  have originalValue := original.glMultiplier_eq
  obtain ⟨uMem, guMem, l, lMem, m, mMem, inverse⟩ := original
  have kMem : k.val ∈ (Ô E).matrix := (mem_intGL.1 h).1
  have kinvMem : k⁻¹.val ∈ (Ô E).matrix := (mem_intGL.1 h).2
  have k'Mem : k'.val ∈ (Ô E).matrix := (mem_intGL.1 hk').1
  have k'invMem : k'⁻¹.val ∈ (Ô E).matrix := (mem_intGL.1 hk').2
  have middle : (k * g * k') * (k'⁻¹ * u) = k * (g * u) := by group
  have shifted : Sat (Ô E).matrix (k * g * k') (k'⁻¹ * u) := by
    refine ⟨mul_mem k'invMem uMem, ?_, l * k'.val, mul_mem lMem k'Mem,
      m * k⁻¹.val, mul_mem mMem kinvMem, ?_⟩
    · rw [← Units.val_mul, middle, Units.val_mul]
      exact mul_mem kMem guMem
    · have productInverse : (k'⁻¹ * u)⁻¹ = u⁻¹ * k' := by group
      have product : k⁻¹ * (k * g * k') = g * k' := by group
      rw [productInverse, Units.val_mul, inverse, add_mul]
      congr 1
      calc
        _ = m * (g * k').val := by rw [Units.val_mul, mul_assoc]
        _ = m * (k⁻¹ * (k * g * k')).val := congrArg (fun z : GL ι (𝔸f E) ↦ m * z.val) product.symm
        _ = _ := by simp only [Units.val_mul, Matrix.mul_assoc]
  rw [shifted.glMultiplier_eq, originalValue, map_mul, map_mul,
    chiFin_det_of_integral (inv_mem hk'), one_mul]

lemma Sat.glMultiplier_transpose (h : Sat (Ô E).matrix b u) (e : b'.val = bᵀ) : glMultiplier b' =
  chiFin u.det := by grind [exists_invTransposeGL_inv_eq isValuationPair_Ohat b, Units.ext (v :=
  invTransposeGL b⁻¹) e, glMultiplier_mul_of_mem, invTransposeGL_mem_intGL, glMultiplier_eq]

/-- If b' is the conjugate transpose of the invertible finite adelic matrix b, then Δ_f(b') is
the complex conjugate of Δ_f(b). -/
lemma glMultiplier_star : glMultiplier (star b) = conj (glMultiplier b) := by
  erw [glMultiplier_transpose ((saturatingElem b).property.map_of_le_comap (conj).mapMatrix _),
    congrArg chiAdelic (_ : _ = star _)] <;> aesop (add simp [glMultiplier, chiFin, υ_star,
    Complex.inv_eq_conj, det_apply', star_mem_Ô, (@starRingEnd_apply (𝔸f E))])

/-- If b, b′ in GL_n(𝔸_f) are such that at every finite place at least one of them has component
1, then Δ_f(bb′) = Δ_f(b)Δ_f(b′). -/
lemma glMultiplier_mul (h : ∀ w, b.map (evalAt w) = 1 ∨ b'.map (evalAt w) = 1) :
  glMultiplier (b * b') = glMultiplier b * glMultiplier b' :=
  (chiFin_congr (by cases h · <;> simp [*, v_det_saturatingElem _ ∘ .of_mem,
  ((saturatingElem (b * b')).property.map_evalAt _).v_det_saturatingElem])).trans (map_mul ..)

/-- Δ_f is multiplicative on blocks: if an invertible finite adelic matrix G is, after
reindexing by a bijection e, block diagonal with invertible blocks g and g′, then Δ_f(G) =
Δ_f(g)Δ_f(g′). -/
lemma glMultiplier_fromBlocks g' {n} [Fintype n] (e : n ≃ ι ⊕ κ) {G} (h : G.val =
  (fromBlocks g.val 0 0 g'.val).submatrix e e) : glMultiplier G = glMultiplier g *
  glMultiplier g' := by
  obtain ⟨⟨_, _, _, _, c, _⟩, _, _, _, _, d, _⟩ := (saturatingElem g).property,
      (saturatingElem g').property
  erw [glMultiplier_eq (u := reindexGL e.symm (blockGL (_, _))) ⟨_, _, _, _, (c.fromBlocks 0 0
    d).submatrix e e, _, eq_add_of_sub_eq rfl⟩, ← map_mul]
  focus congr with
  all_goals
    repeat (first
      | rfl
      | simp_all only [mem_subring_matrix_iff, coe_units_inv, val_det_apply, val_reindexGL_apply,
          val_blockGL_apply, Equiv.symm_symm, det_submatrix_equiv_self, det_classical,
          det_fromBlocks_zero₂₁', finAdele_mul_apply,
          IsDedekindDomain.HeightOneSpectrum.adicCompletion.toCompletion_mul, Units.val_mul,
          inv_submatrix_equiv, Units.isUnit, inv_fromBlocks_zero₂₁_of_isUnit_iff',
          submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.zero_mul,
          neg_zero, zero_add, Matrix.sub_apply, submatrix_apply, reindex_equiv e.symm,
          Equiv.apply_symm_apply, Sum.forall, fromBlocks_apply₁₁, Matrix.add_apply,
          add_sub_cancel_right, implies_true, fromBlocks_apply₁₂, Matrix.zero_apply, sub_self,
          zero_mem, and_self, fromBlocks_apply₂₁, fromBlocks_apply₂₂])

/-- For b, b′ in GL_ι(𝔸_f) with b′ the conjugate transpose of b⁻¹, one has Δ_f(b′)Δ_f(b) =
|Δ_f(b)|² · conj χ_f(det b), where χ_f = υ|·|^(−1/2). -/
lemma glMultiplier_star_inv_mul : glMultiplier (star b⁻¹) * glMultiplier b = ‖glMultiplier
  b‖ ^ 2 * conj (chiFin b.det) := by grind [glMultiplier_star, glMultiplier_inv, Complex.conj_mul']

/-- Let b in GL_ι(𝔸_f) be 1 away from w, and y invertible over E_w with y, b_w y integral and ly
+ m b_w y = 1, l, m integral. Then Δ_f(b) = (υ(ϖ_w)√q_w)^{ord_w det y}, ϖ_w the chosen
uniformiser. -/
lemma glMultiplier_eq_pow_of_local {y} (h : ∀ x ≠ w, b.map (evalAt x) = 1) (s :
  Sat (LocInt w).matrix (b.map (evalAt w)) y) :
  glMultiplier b = (υ.atUnif w * √w.q) ^ (-(v y.val.det).log).toNat := by
  let n := (-(v y.val.det).log).toNat
  have valuation (x : FinPlace E) :
      v ((det (saturatingElem b).val).val x) = v ((locIdele w (uniformizer w) ^ n).val x) := by
    change v ((saturatingElem b).val.val.det x) = _
    obtain rfl | different := eq_or_ne x w
    · have integral : v y.val.det ≤ 1 := (v.mem_integer_iff _).1 (IsIntMatrix.det_mem s.1)
      rw [s.v_det_saturatingElem rfl]
      simp [n, det_ne_zero, WithZero.log_le_iff_le_exp, integral]
    · have localOne := (Sat.of_mem (S := (LocInt x).matrix)
        (g := b.map (evalAt x)) (by rw [h x different]; exact one_mem _)).v_det_saturatingElem rfl
      rw [localOne]
      simp [different]
  have normUniformizer : ‖(uniformizer w).val‖⁻¹ = w.q := by simp [norm_locField_eq_q_zpow]
  have value : chiFin (locIdele w (uniformizer w)) = υ.atUnif w * √w.q := by
    change υ.atUnif w * (↑√(ideleAbs (locFullIdele w (uniformizer w))))⁻¹ = _
    rw [ideleAbs_locFullIdele, ← normUniformizer, Real.sqrt_inv, Complex.ofReal_inv]
  rw [glMultiplier, chiFin_congr valuation, map_pow, value]

/-- For g in GL_ι(𝔸_f), the set of x in Ô^ι with gx in Ô^ι has volume |Δ_f(g)|⁻², for the Haar
measure giving Ô^ι mass one. -/
lemma latticeMeasure_inter_eq_glMultiplier : (latticeMeasure E ι).real
  {x | g *ᵥ x ∈ stdLattice E ι ∧ x ∈ stdLattice E ι} = (‖glMultiplier g‖ ^ 2)⁻¹ := by
  rw [Measure.real, @Set.ext _ {x | _} ((saturatingElem g).val⁻¹.val.mulVec ⁻¹' stdLattice E ι)
      fun x ↦
    ⟨fun e i ↦ (saturatingElem g).property.inv_mul_mem (replicateCol ι x) True (by
        aesop) i i, fun e ↦ by
    simpa using! (saturatingElem g).property.symm.imp (IsIntMatrix.mulVec ·.1 e)
        (IsIntMatrix.mulVec · e)⟩,
    ← Measure.map_apply
    (by fun_prop) isOpen_stdLattice.measurableSet, map_mulVec_haar_finAdele, glMultiplier]
  simp [chiFin, finIdeleAbs]

variable (g : Gf E ι)

/-- For g in the finite adelic unitary group, the number Δ_f(g) = `glMultiplier` of its underlying
invertible matrix. -/
def finMultiplier := glMultiplier g.val

/-- For g in the finite adelic unitary group G_f, Δ_f(g⁻¹) is the complex conjugate of Δ_f(g). -/
lemma finMultiplier_inv : finMultiplier g⁻¹ = conj (finMultiplier g) :=
  .trans congr(glMultiplier $(Units.ext (U.inv_val_eq_conjTranspose g))) glMultiplier_star

lemma finMultiplier_eq_one_of_mem {k} : k ∈ Kf E ι →
  finMultiplier k = 1 := by simp_all [mem_Kf, finMultiplier, glMultiplier_eq ∘ .of_mem]

lemma finMultiplier_ne_zero : finMultiplier g ≠ 0 := (chiFin.toHomUnits _).ne_zero

/-- For g in the finite adelic unitary group, |Δ_f(g)|² equals the index of Ô^ι ∩ g⁻¹Ô^ι in Ô^ι. -/
lemma norm_finMultiplier_sq : ‖finMultiplier g‖ ^ 2 =
  ((stdLattice E ι).comap g.val.val.mulVecLin).relIndex (stdLattice E ι) :=
  inv_injective (flip .trans ((congrArg _ (measure_inter_eq_inv_relIndex_add isCompact_stdLattice
  (isOpen_stdLattice.preimage_of_continuous (f := (g • ·))) _ latticeMeasure_stdLattice)).trans
  (ENNReal.toReal_inv _)) (latticeMeasure_inter_eq_glMultiplier _).symm)

/-- For g in G_f, υ(det g)·Δ_f(g) is the complex conjugate of Δ_f(g), where det g is read as an
idele with component 1 at the infinite places. -/
lemma upsilon_mul_finMultiplier : υ.val (finIdeleIncl g.val.det) * finMultiplier g = conj
  (finMultiplier g) := .symm (finMultiplier_inv g ▸ by simpa [finMultiplier, glMultiplier_inv,
  chiFin, mul_left_eq_self₀, abs_of_nonneg] using congr(‖$(finMultiplier_inv g)‖))

/-- Let S be a set of finite places disjoint from SBar, and g in G_f supported on S ∪ SBar. If a
equals g above S and 1 elsewhere, then Δ_f(g) = |Δ_f(a)|² · conj χ_f(det a). -/
lemma finMultiplier_eq_of_supportedOn {S} (hS : S.IsConjDisjoint) {g : Gf E ι} (hg :
  g ∈ Gf.supportedOn ι S) : let a := cutGL (idem_mul_self S) g.val; finMultiplier g = ‖glMultiplier
    a‖ ^ 2 * conj (chiFin a.det) := by
  rw [finMultiplier, congrArg glMultiplier (GL_ext_evalAt _), glMultiplier_mul,
    glMultiplier_star_inv_mul] <;> intro w <;> by_cases w ∈ S <;> by_cases star w ∈ S
  all_goals
    first
    | solve | simp_all [Gf.atPlace, map_evalAt_cutGL, -coe_units_inv, Units.ext_iff,
        evalAt_star_GL (star_star _), -star_inv, Set.disjoint_left]
    | simpa [Gf.atPlace, map_evalAt_cutGL, -coe_units_inv, Units.ext_iff,
        evalAt_star_GL (star_star _), -star_inv, Set.disjoint_left, *] using!
          g.atPlace_star (star_star w)

end

end GRH

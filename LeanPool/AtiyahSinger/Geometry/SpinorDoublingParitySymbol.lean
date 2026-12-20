/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Algebra.ReciprocalTensorSymbol
public import LeanPool.AtiyahSinger.Geometry.SpinCliffordSymbol
public import LeanPool.AtiyahSinger.Geometry.SpinComplexificationFrameSymbol
public import LeanPool.AtiyahSinger.Topology.SpinorTensorExteriorParity

/-!
# The original positive spin tensor block and the exterior parity symbol

Public module ID: M1464.

Both spin factors use the same principal frame. The original reciprocal
normalization makes the reverse Clifford blocks negative. Consequently the
positive product block is intertwined with the exterior symbol after the
specified minus sign on the second source summand. The comparison below
retains the original bundle isomorphisms and canonical complexified metric.

Source: SG I.5 and III.12, the graded Clifford tensor construction.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle
open scoped TensorProduct

attribute [local instance] spinGroupTopology spinGroup_isTopologicalGroup
  orientedOrthogonalFrameTopology exteriorAlgebraNormedAddCommGroup exteriorAlgebraNormedSpace
  associatedVectorFiberAddCommGroup associatedVectorFiberModule associatedVectorTotalTopology
  ComplexBundle.sumTopology ComplexBundle.tensorTopology ComplexBundle.exteriorTopology
  ComplexBundle.exteriorParityTopology


private theorem linearMap_prod_tmul_ext_of_equiv {A B C D R : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D] [AddCommGroup R] [Module ℂ R]
    (even : A ≃ₗ[ℂ] B) (odd : C ≃ₗ[ℂ] D)
    (f g : ((B ⊗[ℂ] B) × (D ⊗[ℂ] D)) →ₗ[ℂ] R)
    (h₀ : ∀ s t, f (even s ⊗ₜ[ℂ] even t, 0) = g (even s ⊗ₜ[ℂ] even t, 0))
    (h₁ : ∀ s t, f (0, odd s ⊗ₜ[ℂ] odd t) = g (0, odd s ⊗ₜ[ℂ] odd t)) :
    f = g := by
  apply LinearMap.prod_ext
  · apply TensorProduct.ext'
    intro a b
    obtain ⟨s, rfl⟩ := even.surjective a
    obtain ⟨t, rfl⟩ := even.surjective b
    exact h₀ s t
  · apply TensorProduct.ext'
    intro a b
    obtain ⟨s, rfl⟩ := odd.surjective a
    obtain ⟨t, rfl⟩ := odd.surjective b
    exact h₁ s t


private theorem pureTensor_block_values {A B C D H R : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
    [AddCommGroup H] [Module ℂ H] [AddCommGroup R] [Module ℂ R]
    (m₀ : A ≃ₗ[ℂ] B) (m₁ : C ≃ₗ[ℂ] D)
    (j₀ : A →ₗ[ℂ] H) (j₁ : C →ₗ[ℂ] H)
    (G : ((B ⊗[ℂ] B) × (D ⊗[ℂ] D)) →ₗ[ℂ] R) (L : H ⊗[ℂ] H →ₗ[ℂ] R)
    (h : ∀ s t u v, G (m₀ s ⊗ₜ[ℂ] m₀ t, m₁ u ⊗ₜ[ℂ] m₁ v) =
      L (j₀ s ⊗ₜ[ℂ] j₀ t + j₁ u ⊗ₜ[ℂ] j₁ v)) :
    (∀ s t, G (m₀ s ⊗ₜ[ℂ] m₀ t, 0) = L (j₀ s ⊗ₜ[ℂ] j₀ t)) ∧
      (∀ u v, G (0, -(m₁ u ⊗ₜ[ℂ] m₁ v)) = -L (j₁ u ⊗ₜ[ℂ] j₁ v)) := by
  constructor
  · intro s t
    simpa only [map_zero, TensorProduct.zero_tmul, add_zero] using h s t 0 0
  · intro u v
    have h₁ : G (0, m₁ u ⊗ₜ[ℂ] m₁ v) = L (j₁ u ⊗ₜ[ℂ] j₁ v) := by
      simpa only [map_zero, TensorProduct.zero_tmul, zero_add] using h 0 0 u v
    simpa only [← G.map_neg, Prod.neg_mk, neg_zero] using congrArg Neg.neg h₁

private theorem linearMap_prod_tmul_sign_compare {A B C D T R : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup R] [Module ℂ R]
    (even : A ≃ₗ[ℂ] B) (odd : C ≃ₗ[ℂ] D)
    (L : ((B ⊗[ℂ] B) × (D ⊗[ℂ] D)) →ₗ[ℂ] T)
    (G₀ : ((B ⊗[ℂ] B) × (D ⊗[ℂ] D)) →ₗ[ℂ] R) (G₁ : T →ₗ[ℂ] R) (M : R →ₗ[ℂ] R)
    (he : ∀ s t, G₁ (L (even s ⊗ₜ[ℂ] even t, 0)) = M (G₀ (even s ⊗ₜ[ℂ] even t, 0)))
    (ho : ∀ s t, G₁ (L (0, odd s ⊗ₜ[ℂ] odd t)) = M (G₀ (0, -(odd s ⊗ₜ[ℂ] odd t))))
    (z : (B ⊗[ℂ] B) × (D ⊗[ℂ] D)) :
    G₁ (L z) = M (G₀ (z.1, -z.2)) := by
  let J : ((B ⊗[ℂ] B) × (D ⊗[ℂ] D)) →ₗ[ℂ] ((B ⊗[ℂ] B) × (D ⊗[ℂ] D)) :=
    LinearMap.id.prodMap (-LinearMap.id)
  have h : G₁.comp L = M.comp (G₀.comp J) := by
    apply linearMap_prod_tmul_ext_of_equiv even odd
    · intro s t
      simpa only [LinearMap.comp_apply, J, LinearMap.prodMap_apply, LinearMap.id_apply,
        LinearMap.neg_apply, neg_zero] using he s t
    · exact ho
  exact LinearMap.congr_fun h z

private theorem reciprocalTensorSymbol_even_transport {H₀ H₁ : Type*}
    [AddCommGroup H₀] [Module ℂ H₀] [AddCommGroup H₁] [Module ℂ H₁]
    (X Y : H₀ →ₗ[ℂ] H₁) (X' Y' : H₁ →ₗ[ℂ] H₀) (s t : H₀) {a b : H₁}
    (hx : X s = a) (hy : Y t = b) :
    reciprocalTensorSymbol X (-X') Y (-Y') (s ⊗ₜ[ℂ] t, 0) =
      (a ⊗ₜ[ℂ] t, s ⊗ₜ[ℂ] b) := by
  simp only [reciprocalTensorSymbol, LinearMap.prod_apply, Function.prod_apply,
    LinearMap.coprod_apply, map_zero, add_zero, TensorProduct.map_tmul,
    LinearMap.id_apply, hx, hy]

private theorem reciprocalTensorSymbol_odd_transport {H₀ H₁ : Type*}
    [AddCommGroup H₀] [Module ℂ H₀] [AddCommGroup H₁] [Module ℂ H₁]
    (X Y : H₀ →ₗ[ℂ] H₁) (X' Y' : H₁ →ₗ[ℂ] H₀) (s t : H₁) {a b : H₀}
    (hx : X' s = a) (hy : Y' t = b) :
    reciprocalTensorSymbol X (-X') Y (-Y') (0, s ⊗ₜ[ℂ] t) =
      (s ⊗ₜ[ℂ] b, (-a) ⊗ₜ[ℂ] t) := by
  simp only [reciprocalTensorSymbol, LinearMap.prod_apply, Function.prod_apply,
    LinearMap.coprod_apply, LinearMap.neg_apply, map_zero, zero_add, TensorProduct.map_tmul,
    LinearMap.id_apply, hx, hy, TensorProduct.tmul_neg, neg_neg]

private theorem doubledTensor_even_evaluate {T R : Type*}
    [AddCommGroup T] [Module ℂ T] [AddCommGroup R] [Module ℂ R]
    (F : T ⊗[ℂ] T →ₗ[ℂ] R) (M : R →ₗ[ℂ] R) (X Y Γ : T →ₗ[ℂ] T)
    (s t : T) (hΓ : Γ s = s)
    (h : F ((TensorProduct.map X (LinearMap.id : T →ₗ[ℂ] T) +
      TensorProduct.map Γ Y) (s ⊗ₜ[ℂ] t)) =
      M (F (s ⊗ₜ[ℂ] t))) : F (X s ⊗ₜ[ℂ] t + s ⊗ₜ[ℂ] Y t) = M (F (s ⊗ₜ[ℂ] t)) := by
  simpa only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply, hΓ] using h

private theorem doubledTensor_odd_evaluate {T R : Type*}
    [AddCommGroup T] [Module ℂ T] [AddCommGroup R] [Module ℂ R]
    (F : T ⊗[ℂ] T →ₗ[ℂ] R) (M : R →ₗ[ℂ] R) (X Y Γ : T →ₗ[ℂ] T)
    (s t : T) (hΓ : Γ s = -s)
    (h : F ((TensorProduct.map X (LinearMap.id : T →ₗ[ℂ] T) +
      TensorProduct.map Γ Y) (s ⊗ₜ[ℂ] t)) =
      M (F (s ⊗ₜ[ℂ] t))) :
    F (s ⊗ₜ[ℂ] Y t + (-X s) ⊗ₜ[ℂ] t) = M (-F (s ⊗ₜ[ℂ] t)) := by
  have h' : F (X s ⊗ₜ[ℂ] t + -(s ⊗ₜ[ℂ] Y t)) = M (F (s ⊗ₜ[ℂ] t)) := by
    simpa only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply, hΓ,
      TensorProduct.neg_tmul] using h
  have hneg : s ⊗ₜ[ℂ] Y t + (-X s) ⊗ₜ[ℂ] t =
      -(X s ⊗ₜ[ℂ] t + -(s ⊗ₜ[ℂ] Y t)) := by
    rw [TensorProduct.neg_tmul]
    abel
  rw [hneg, map_neg, h', map_neg]


variable {m : ℕ} {B P : Type*} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace B] [TopologicalSpace P]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (2 * m))) E)]
  {o : ∀ x, Orientation ℝ (E x) (Fin (2 * m))}
  [MulAction (spinGroup (realSpinorQuadraticForm m))ᵐᵒᵖ P]
  [ContinuousSMul (spinGroup (realSpinorQuadraticForm m))ᵐᵒᵖ P]
  {projection : P → B}
  [FiberBundle (EuclideanSpace ℝ (Fin (2 * m))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (2 * m))) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (2 * m))) E]
  {hm : 0 < m}
  {hP : IsPrincipalBundle (spinGroup (realSpinorQuadraticForm m)) projection}

private theorem spinorTensor_frame_symbol
    (S : TopologicalSpinStructure m E o hm hP)
    (e : ComplexSpinor m ≃ₗ[ℂ] Module.Dual ℂ (ComplexSpinor m))
    (he : ∀ (a : CliffordAlgebra (complexSpinorQuadraticForm m)) (s t : ComplexSpinor m),
      e (complexSpinorRepresentation m a s) t = e s (complexSpinorRepresentation m (star a) t))
    (b : B) (p : P) (hp : projection p = b) (v w : E b) :
    let := (complexificationHermitianCore (E b)).toNormedAddCommGroup
    let := InnerProductSpace.ofCore (complexificationHermitianCore (E b)).toCore
    let W := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (EuclideanSpace ℂ (Fin m)))
    let H := HalfSpinorBundle m hP
    let Φ := complexSpinorDoublingExteriorEquiv m e
    let ext := ExteriorAlgebra.map (S.complexificationFrame p b hp).toLinearMap
    let L := ext.toLinearMap.comp Φ.toLinearMap
    let mk (i : ZMod 2) := associatedVectorFiberMkLinearEquiv hP
      (complexSpinParityContRepresentation m i) p hp
    let ξ : ℂ ⊗[ℝ] E b := (1 : ℂ) ⊗ₜ[ℝ] v + Complex.I ⊗ₜ[ℝ] w
    let M := cliffordSymbol ξ
    ∀ (G₀ : ((H 0 b ⊗[ℂ] H 0 b) × (H 1 b ⊗[ℂ] H 1 b)) →ₗ[ℂ]
          ExteriorAlgebra ℂ (ℂ ⊗[ℝ] E b))
      (G₁ : ((H 1 b ⊗[ℂ] H 0 b) × (H 0 b ⊗[ℂ] H 1 b)) →ₗ[ℂ]
          ExteriorAlgebra ℂ (ℂ ⊗[ℝ] E b)),
      (∀ (s t : W 0) (u v : W 1), G₀ (mk 0 s ⊗ₜ[ℂ] mk 0 t, mk 1 u ⊗ₜ[ℂ] mk 1 v) =
        L (s.val ⊗ₜ[ℂ] t.val + u.val ⊗ₜ[ℂ] v.val)) →
      (∀ (s₁ t₁ : W 1) (s₀ t₀ : W 0), G₁ (mk 1 s₁ ⊗ₜ[ℂ] mk 0 t₀, mk 0 s₀ ⊗ₜ[ℂ] mk 1 t₁) =
        L (s₁.val ⊗ₜ[ℂ] t₀.val + s₀.val ⊗ₜ[ℂ] t₁.val)) →
      ∀ z : (H 0 b ⊗[ℂ] H 0 b) × (H 1 b ⊗[ℂ] H 1 b),
        G₁ (reciprocalTensorSymbol (S.cliffordParity b v 0) (-(S.cliffordParity b v 1))
          (S.cliffordParity b w 0) (-(S.cliffordParity b w 1)) z) = M (G₀ (z.1, -z.2)) := by
  classical
  intro normBundle innerBundle W H Φ ext L mk ξ M G₀ G₁ sameParity hG₁ z
  let := normBundle
  let := innerBundle
  let x := realSpinorCoordinateIsometry m ((S.frame p b hp).symm v)
  let y := realSpinorCoordinateIsometry m ((S.frame p b hp).symm w)
  have hmk (i : ZMod 2) (u : E b) (s : W i) :
      S.cliffordParity b u i (mk i s) =
        mk (i + 1) (cliffordSymbolParity
          (realSpinorCoordinateIsometry m ((S.frame p b hp).symm u)) i s) :=
    S.cliffordParity_apply_mk p b hp u i s
  have hγ₀ (s : W 0) : complexSpinorChirality m s.val = s.val := by
    rw [complexSpinorChirality_eq_involute]
    exact CliffordAlgebra.involute_eq_of_mem_even s.property
  have hγ₁ (s : W 1) : complexSpinorChirality m s.val = -s.val := by
    rw [complexSpinorChirality_eq_involute]
    exact CliffordAlgebra.involute_eq_of_mem_odd s.property
  -- The original frame sends the real and imaginary coordinates to the specified two vectors.
  have hsymbol (q : ComplexSpinor m ⊗[ℂ] ComplexSpinor m) :
      L ((TensorProduct.map (cliffordSymbol x)
        (LinearMap.id : Module.End ℂ (ComplexSpinor m)) +
        TensorProduct.map (complexSpinorChirality m) (cliffordSymbol y)) q) = M (L q) := by
    change ext (Φ _) = cliffordSymbol ξ (ext (Φ q))
    have h := S.complexificationFrame_symbol e he p b hp x y q
    simpa only [x, y, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.apply_symm_apply, ξ, ext, Φ] using h
  have hG := pureTensor_block_values (mk 0) (mk 1) (W 0).subtype (W 1).subtype G₀ L sameParity
  have hG₀ := hG.1
  have hG₀' := hG.2
  let D := reciprocalTensorSymbol (S.cliffordParity b v 0) (-(S.cliffordParity b v 1))
    (S.cliffordParity b w 0) (-(S.cliffordParity b w 1))
  -- Compare the even-even and odd-odd source blocks on their original pure representatives.
  have heven (s t : W 0) : G₁ (D (mk 0 s ⊗ₜ[ℂ] mk 0 t, 0)) =
      cliffordSymbol ξ (G₀ (mk 0 s ⊗ₜ[ℂ] mk 0 t, 0)) := by
    have hd := reciprocalTensorSymbol_even_transport (S.cliffordParity b v 0)
      (S.cliffordParity b w 0) (S.cliffordParity b v 1) (S.cliffordParity b w 1)
      (mk 0 s) (mk 0 t) (hmk 0 v s) (hmk 0 w t)
    refine (congrArg G₁ hd).trans ?_
    refine (hG₁ (cliffordSymbolParity x 0 s) (cliffordSymbolParity y 0 t) s t).trans ?_
    have h := doubledTensor_even_evaluate L M (cliffordSymbol x) (cliffordSymbol y)
      (complexSpinorChirality m) s.val t.val (hγ₀ s) (hsymbol (s.val ⊗ₜ[ℂ] t.val))
    exact h.trans (congrArg M (hG₀ s t)).symm
  have hodd (s t : W 1) : G₁ (D (0, mk 1 s ⊗ₜ[ℂ] mk 1 t)) =
      cliffordSymbol ξ (G₀ (0, -(mk 1 s ⊗ₜ[ℂ] mk 1 t))) := by
    have hd := reciprocalTensorSymbol_odd_transport (S.cliffordParity b v 0)
      (S.cliffordParity b w 0) (S.cliffordParity b v 1) (S.cliffordParity b w 1)
      (mk 1 s) (mk 1 t) (hmk 1 v s) (hmk 1 w t)
    have hneg := (mk 0).map_neg (cliffordSymbolParity x 1 s)
    let eval (v : H 0 b) := G₁ (mk 1 s ⊗ₜ[ℂ] mk 0 (cliffordSymbolParity y 1 t), v ⊗ₜ[ℂ] mk 1 t)
    refine (congrArg G₁ hd).trans ((congrArg eval hneg).symm.trans ?_)
    have hleft := hG₁ s t (-(cliffordSymbolParity x 1 s)) (cliffordSymbolParity y 1 t)
    refine hleft.trans ?_
    have h := doubledTensor_odd_evaluate L M (cliffordSymbol x) (cliffordSymbol y)
      (complexSpinorChirality m) s.val t.val (hγ₁ s) (hsymbol (s.val ⊗ₜ[ℂ] t.val))
    exact h.trans (congrArg M (hG₀' s t)).symm
  exact linearMap_prod_tmul_sign_compare (mk 0) (mk 1) D G₀ G₁ M heven hodd z

-- Keep the original associated, tensor and parity instances in the two pure-tensor comparisons.
/-- The original positive reciprocal spin product has the prescribed exterior parity symbol. -/
theorem TopologicalSpinStructure.exists_spinorTensor_exteriorParity_symbol_iso
    (S : TopologicalSpinStructure m E o hm hP)
    (e : ComplexSpinor m ≃ₗ[ℂ] Module.Dual ℂ (ComplexSpinor m))
    (he : ∀ (a : CliffordAlgebra (complexSpinorQuadraticForm m)) (s t : ComplexSpinor m),
      e (complexSpinorRepresentation m a s) t = e s (complexSpinorRepresentation m (star a) t)) :
    letI := ComplexBundle.complexificationTopology (EuclideanSpace ℝ (Fin (2 * m))) E
    letI := ComplexBundle.exteriorParityTopology (E := fun b ↦ ℂ ⊗[ℝ] E b) (m : ZMod 2)
    letI := ComplexBundle.exteriorParityTopology (E := fun b ↦ ℂ ⊗[ℝ] E b) ((m : ZMod 2) + 1)
    let H := HalfSpinorBundle m hP
    let Q (i : ZMod 2) := fun b ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (ℂ ⊗[ℝ] E b)) i
    ∃ d₀ : ComplexBundle.Iso
        ((fun b ↦ H 0 b ⊗[ℂ] H 0 b) ×ᵇ (fun b ↦ H 1 b ⊗[ℂ] H 1 b))
        (fun b ↦ Q (m : ZMod 2) b),
      ∃ d₁ : ComplexBundle.Iso
          ((fun b ↦ H 1 b ⊗[ℂ] H 0 b) ×ᵇ (fun b ↦ H 0 b ⊗[ℂ] H 1 b))
          (fun b ↦ Q ((m : ZMod 2) + 1) b),
        ∀ (b : B) (v w : E b) (z : (H 0 b ⊗[ℂ] H 0 b) × (H 1 b ⊗[ℂ] H 1 b)),
          letI := (complexificationHermitianCore (E b)).toNormedAddCommGroup
          letI := InnerProductSpace.ofCore (complexificationHermitianCore (E b)).toCore
          d₁.linearEquiv b
              (reciprocalTensorSymbol (S.cliffordParity b v 0) (-(S.cliffordParity b v 1))
                (S.cliffordParity b w 0) (-(S.cliffordParity b w 1)) z) =
            cliffordSymbolParity ((1 : ℂ) ⊗ₜ[ℝ] v + Complex.I ⊗ₜ[ℝ] w) (m : ZMod 2)
              (d₀.linearEquiv b (z.1, -z.2)) := by
  classical
  let := ComplexBundle.complexificationTopology (EuclideanSpace ℝ (Fin (2 * m))) E
  let := ComplexBundle.exteriorParityTopology (E := fun b ↦ ℂ ⊗[ℝ] E b) (m : ZMod 2)
  let := ComplexBundle.exteriorParityTopology (E := fun b ↦ ℂ ⊗[ℝ] E b) ((m : ZMod 2) + 1)
  have parity := S.exists_spinorTensor_exteriorParity_iso e he
  let d₀ := parity.choose
  let d₁ := parity.choose_spec.choose
  have h₀ := parity.choose_spec.choose_spec.1
  have h₁ := parity.choose_spec.choose_spec.2
  refine ⟨d₀, d₁, ?_⟩
  intro b v w z
  let := (complexificationHermitianCore (E b)).toNormedAddCommGroup
  let := InnerProductSpace.ofCore (complexificationHermitianCore (E b)).toCore
  let p : P := (hP.projection_properties.2.2 b).choose
  have hp : projection p = b := (hP.projection_properties.2.2 b).choose_spec
  let G₀ := (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (ℂ ⊗[ℝ] E b))
    (m : ZMod 2)).subtype.comp (d₀.linearEquiv b).toLinearMap
  let G₁ := (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (ℂ ⊗[ℝ] E b))
    ((m : ZMod 2) + 1)).subtype.comp (d₁.linearEquiv b).toLinearMap
  apply Subtype.ext
  exact spinorTensor_frame_symbol S e he b p hp v w G₀ G₁ (h₀ b p hp) (h₁ b p hp) z

end AtiyahSinger

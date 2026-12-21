/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126NonnormalFiniteIndexPilot
public import LeanPool.CyclicCompressionKMS.C126TypedCyclicPhysicalRealization

/-! The finite-index lift starts from an actual finite Kraus family, its completeness and its
all-input subgroup covariance. The state conclusion also uses its specified whole return. -/

@[expose] public section

noncomputable section
namespace C126NonnormalFiniteIndex
open C126TypedCyclicPhysicalRealization
open scoped BigOperators Matrix Kronecker ComplexOrder
attribute [local instance] Classical.propDecidable

/-- The condition that the adjoint is a two-sided inverse of the matrix. -/
def TwoSided {A : Type} [Fintype A] (U : Sq A) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1

theorem tensor_twoSided {A B : Type} [Fintype A] [Fintype B]
    (U : Sq A) (V : Sq B) (hU : TwoSided U) (hV : TwoSided V) :
    TwoSided (U ⊗ₖ V) := by
  constructor
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      hU.1, hV.1, Matrix.one_kronecker_one]
    ext x y
    by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy]
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      hU.2, hV.2, Matrix.one_kronecker_one]
    ext x y
    by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy]

theorem unitary_twoSided {A : Type} [Fintype A]
    (U : Matrix.unitaryGroup A ℂ) : TwoSided (U : Sq A) := U.property

/-- Constant-fiber specialization of the accepted sector placement. -/
abbrev place {Q D A : Type} [Fintype D] [Fintype A]
    (q : Q) (Y : Sq (A × D)) : Sq (A × Cat Q D) :=
  C126TypedCyclicPhysicalRealization.place (B := fun _ : Q => D) q Y

section Sectors
variable {Q D A : Type} [Fintype Q] [Fintype D] [Fintype A]

/-- The joint matrix block obtained by compressing to a single catalyst coset. -/
def block (q : Q) (X : Sq (A × Cat Q D)) : Sq (A × D) :=
  (includeSector A (fun _ : Q => D) q)ᴴ * X * includeSector A (fun _ : Q => D) q

theorem block_apply (q : Q) (X : Sq (A × Cat Q D)) (s t : A) (a b : D) :
    block q X (s,a) (t,b) = X (s,⟨q,a⟩) (t,⟨q,b⟩) := by
  rw [block, includeSector, adj_inclusion_mul, mul_inclusion]
  rfl

theorem block_place_same (q : Q) (Y : Sq (A × D)) : block q (place q Y) = Y := by
  ext x y
  rcases x with ⟨s,a⟩
  rcases y with ⟨t,b⟩
  rw [block_apply]
  exact place_same (B := fun _ : Q => D) q Y s t a b

theorem block_place_other (q p : Q) (h : q ≠ p) (Y : Sq (A × D)) :
    block q (place p Y) = 0 := by
  ext x y
  rcases x with ⟨s,a⟩
  rcases y with ⟨t,b⟩
  rw [block_apply]
  exact place_other_left (B := fun _ : Q => D) p q q Y s t a b h

/-- The new sector-PERMUTING inclusion identity; labels need not be fixed. -/
theorem tensor_monomial_include (e : Q ≃ Q) (U : Sq A) (W : Q → Sq D) (q : Q) :
    (U ⊗ₖ monomial e W) * includeSector A (fun _ : Q => D) q =
      includeSector A (fun _ : Q => D) (e q) * (U ⊗ₖ W q) := by
  classical
  rw [includeSector, mul_inclusion]
  ext x y
  rcases x with ⟨s,p,a⟩
  rcases y with ⟨t,b⟩
  by_cases hp : p = e q <;>
    simp [hp, includeSector, inclusion, sectorEmbedding_apply, monomial,
    Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.submatrix_apply, ite_and]

/-- Pure matrix lemma used with the DERIVED global/local unitaries and identity. -/
theorem permuting_compression {B : Type} [Fintype B]
    (U : Sq B) (a : Sq (A × D)) (i j : Rect B (A × D))
    (hU : TwoSided U) (ha : TwoSided a) (hi : U * i = j * a)
    (X : Sq B) :
    jᴴ * (U * X * Uᴴ) * j = a * (iᴴ * X * i) * aᴴ := by
  have hadj : iᴴ * Uᴴ = aᴴ * jᴴ := by
    simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hi
  have hc : jᴴ * U = a * iᴴ := by
    calc
      jᴴ * U = a * (aᴴ * jᴴ) * U := by
        rw [← Matrix.mul_assoc a aᴴ, ha.2]
        simp
      _ = a * (iᴴ * Uᴴ) * U := by rw [← hadj]
      _ = a * iᴴ := by simp only [Matrix.mul_assoc, hU.1, Matrix.mul_one]
  calc
    jᴴ * (U * X * Uᴴ) * j = (jᴴ * U) * X * (jᴴ * U)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    _ = _ := by rw [hc]; simp only [Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem place_intertwiner {B : Type} [Fintype B]
    (U : Sq B) (a : Sq (A × D)) (i j : Rect B (A × D))
    (hi : U * i = j * a) (Y : Sq (A × D)) :
    U * (i * Y * iᴴ) * Uᴴ = j * (a * Y * aᴴ) * jᴴ := by
  have hadj : iᴴ * Uᴴ = aᴴ * jᴴ := by
    simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hi
  calc
    U * (i * Y * iᴴ) * Uᴴ = (U * i) * Y * (iᴴ * Uᴴ) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hi, hadj]; simp only [Matrix.mul_assoc]

end Sectors

section KrausConjugation
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

theorem conjugatedKraus_action (F : I → Rect B A) (P : Sq A) (R : Sq B)
    (Y : Sq A) :
    krausLinear (fun i => R * F i * P) Y =
      R * krausLinear F (P * Y * Pᴴ) * Rᴴ := by
  change (∑ i, (R * F i * P) * Y * (R * F i * P)ᴴ) =
    R * (∑ i, F i * (P * Y * Pᴴ) * (F i)ᴴ) * Rᴴ
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem conjugatedKraus_complete [DecidableEq A] (F : I → Rect B A) (P : Sq A) (R : Sq B)
    (hF : Complete F) (hP : TwoSided P) (hR : TwoSided R) :
    Complete (fun i => R * F i * P) := by
  change (∑ i, (R * F i * P)ᴴ * (R * F i * P)) = 1
  have hi (i : I) : (R * F i * P)ᴴ * (R * F i * P) =
      Pᴴ * ((F i)ᴴ * F i) * P := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Rᴴ R, hR.1]
    simp
  simp_rw [hi]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  change Pᴴ * (∑ i, (F i)ᴴ * F i) * P = 1
  rw [hF, Matrix.mul_one]
  have hp := hP.1
  ext x y
  by_cases hxy : x = y <;>
    simpa only [Matrix.one_apply, hxy] using congrFun (congrFun hp x) y

end KrausConjugation

section Physical
variable {G S T D I : Type} [Group G]
variable (K : Subgroup G) [K.FiniteIndex]
variable [Fintype S] [Fintype T] [Fintype D] [Fintype I]
/-- The finite coset index used to define the ambient physical channel. -/
local instance physicalCosetFintype : Fintype (G ⧸ K) := K.fintypeQuotientOfFiniteIndex
variable (US : G →* Matrix.unitaryGroup S ℂ)
variable (UT : G →* Matrix.unitaryGroup T ℂ)
variable (VD : K →* Matrix.unitaryGroup D ℂ)
variable (F : I → Rect (T × D) (S × D))

/-- The input-side action of the inverse coset representative, with identity on the retained
catalyst. -/
def pull (q : G ⧸ K) : Sq (S × D) :=
  (US ((representative K q)⁻¹) : Sq S) ⊗ₖ (1 : Sq D)

/-- The output-side action of the coset representative, with identity on the retained catalyst. -/
def push (q : G ⧸ K) : Sq (T × D) :=
  (UT (representative K q) : Sq T) ⊗ₖ (1 : Sq D)

/-- The local Kraus operator transported by the input and output coset actions. -/
def localKraus (q : G ⧸ K) (i : I) : Rect (T × D) (S × D) :=
  push (D := D) K UT q * F i * pull (D := D) K US q

/-- The linear channel branch associated with the transported Kraus operators at one coset. -/
def branch (q : G ⧸ K) : Sq (S × D) →ₗ[ℂ] Sq (T × D) :=
  krausLinear (localKraus K US UT F q)

/-- The transported local Kraus operator placed in its coset on both domain and codomain. -/
def globalKraus (z : (G ⧸ K) × I) :
    Rect (T × Cat (G ⧸ K) D) (S × Cat (G ⧸ K) D) :=
  liftLocal z.1 z.1 (localKraus K US UT F z.1 z.2)

/-- The ambient linear channel obtained from all cosets' lifted Kraus operators. -/
def liftChannel : Sq (S × Cat (G ⧸ K) D) →ₗ[ℂ] Sq (T × Cat (G ⧸ K) D) :=
  krausLinear (globalKraus K US UT F)

/-- The action on one joint fiber, combining the ambient representation and the subgroup cocycle. -/
def localAction {A : Type} [Fintype A]
    (U : G →* Matrix.unitaryGroup A ℂ) (g : G) (q : G ⧸ K) : Sq (A × D) :=
  (U g : Sq A) ⊗ₖ (VD (cocycle K g q) : Sq D)

/-- The joint ambient action combining the external representation and the induced catalyst
representation. -/
def globalAction {A : Type} [Fintype A]
    (U : G →* Matrix.unitaryGroup A ℂ) (g : G) : Sq (A × Cat (G ⧸ K) D) :=
  (U g : Sq A) ⊗ₖ inducedMatrix K VD g

omit [K.FiniteIndex] in
theorem pull_twoSided (q : G ⧸ K) : TwoSided (pull (D := D) K US q) := by
  apply tensor_twoSided _ _ (unitary_twoSided _)
  constructor <;> simp

omit [K.FiniteIndex] in
theorem push_twoSided (q : G ⧸ K) : TwoSided (push (D := D) K UT q) := by
  apply tensor_twoSided _ _ (unitary_twoSided _)
  constructor <;> simp

omit [K.FiniteIndex] in
theorem localAction_twoSided {A : Type} [Fintype A]
    (U : G →* Matrix.unitaryGroup A ℂ) (g : G) (q : G ⧸ K) :
    TwoSided (localAction K VD U g q) :=
  tensor_twoSided _ _ (unitary_twoSided _) (unitary_twoSided _)

theorem globalAction_twoSided {A : Type} [Fintype A]
    (U : G →* Matrix.unitaryGroup A ℂ) (g : G) :
    TwoSided (globalAction K VD U g) :=
by
  apply tensor_twoSided _ _ (unitary_twoSided _)
  have hm := inducedMatrix_unitary K VD g
  constructor
  · ext x y
    by_cases hxy : x = y <;>
      simpa only [Matrix.one_apply, hxy] using congrFun (congrFun hm.1 x) y
  · ext x y
    by_cases hxy : x = y <;>
      simpa only [Matrix.one_apply, hxy] using congrFun (congrFun hm.2 x) y

omit [K.FiniteIndex] in
theorem branch_formula (q : G ⧸ K) (Y : Sq (S × D)) :
    branch K US UT F q Y =
      push (D := D) K UT q * krausLinear F (pull (D := D) K US q * Y * (pull (D := D) K US q)ᴴ) *
        (push (D := D) K UT q)ᴴ :=
  conjugatedKraus_action F (pull (D := D) K US q) (push (D := D) K UT q) Y

omit [K.FiniteIndex] in
theorem localKraus_complete (hF : Complete F) (q : G ⧸ K) :
    Complete (localKraus K US UT F q) :=
  conjugatedKraus_complete F _ _ hF (pull_twoSided K US q) (push_twoSided K UT q)

theorem globalKraus_complete (hF : Complete F) : Complete (globalKraus K US UT F) := by
  change (∑ z, (globalKraus K US UT F z)ᴴ * globalKraus K US UT F z) = 1
  rw [Fintype.sum_prod_type]
  simp only [globalKraus, lift_weight]
  simp_rw [place_sum]
  have hc (q : G ⧸ K) :
      (∑ i, (localKraus K US UT F q i)ᴴ * localKraus K US UT F q i) = 1 :=
    localKraus_complete K US UT F hF q
  simp_rw [hc]
  have hr := sector_resolution (A := S) (B := fun _ : G ⧸ K => D)
  ext x y
  by_cases hxy : x = y <;>
    simpa only [place, C126TypedCyclicPhysicalRealization.place, Matrix.mul_one,
      Matrix.one_apply, hxy] using congrFun (congrFun hr x) y

/-- The SAME constructed finite Kraus channel on EVERY input matrix. -/
theorem liftChannel_formula (X : Sq (S × Cat (G ⧸ K) D)) :
    liftChannel K US UT F X =
      ∑ q : G ⧸ K, place q (branch K US UT F q (block q X)) := by
  change (∑ z, globalKraus K US UT F z * X * (globalKraus K US UT F z)ᴴ) = _
  rw [Fintype.sum_prod_type]
  simp only [globalKraus, lift_conjugate]
  apply Finset.sum_congr rfl
  intro q _
  rw [place_sum (B := fun _ : G ⧸ K => D) q]
  rw [← compress_eq (B := fun _ : G ⧸ K => D) q X]
  rfl

theorem liftChannel_trace (hF : Complete F) (X : Sq (S × Cat (G ⧸ K) D)) :
    Matrix.trace (liftChannel K US UT F X) = Matrix.trace X :=
  applyKraus_trace _ (globalKraus_complete K US UT F hF) X

theorem liftChannel_amplified_posSemidef {W : Type} [Finite W]
    (Z : Sq (W × (S × Cat (G ⧸ K) D))) (hZ : Z.PosSemidef) :
    (amplify (liftChannel K US UT F) Z).PosSemidef :=
  amplify_applyKraus_posSemidef (globalKraus K US UT F) Z hZ

theorem action_include {A : Type} [Fintype A]
    (U : G →* Matrix.unitaryGroup A ℂ) (g : G) (q : G ⧸ K) :
    globalAction K VD U g * includeSector A (fun _ : G ⧸ K => D) q =
      includeSector A (fun _ : G ⧸ K => D) (g • q) * localAction K VD U g q :=
  tensor_monomial_include (cosetPermutation K g) (U g : Sq A)
    (fun p => (VD (cocycle K g p) : Sq D)) q

theorem action_compress {A : Type} [Fintype A]
    (U : G →* Matrix.unitaryGroup A ℂ) (g : G) (q : G ⧸ K)
    (X : Sq (A × Cat (G ⧸ K) D)) :
    block (g • q) (globalAction K VD U g * X * (globalAction K VD U g)ᴴ) =
      localAction K VD U g q * block q X * (localAction K VD U g q)ᴴ :=
  permuting_compression _ _ _ _ (globalAction_twoSided K VD U g)
    (localAction_twoSided K VD U g q) (action_include K VD U g q) X

omit [K.FiniteIndex] in
theorem pull_action_square (g : G) (q : G ⧸ K) :
    pull (D := D) K US (g • q) * localAction K VD US g q =
      ((US (cocycle K g q : G) : Sq S) ⊗ₖ (VD (cocycle K g q) : Sq D)) *
        pull (D := D) K US q := by
  have hg : (representative K (g • q))⁻¹ * g =
      (cocycle K g q : G) * (representative K q)⁻¹ := by
    change (representative K (g • q))⁻¹ * g =
      ((representative K (g • q))⁻¹ * g * representative K q) *
        (representative K q)⁻¹
    group
  simp only [pull, localAction, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, ← Matrix.UnitaryGroup.mul_val, ← map_mul, hg]

omit [K.FiniteIndex] in
theorem push_action_square (g : G) (q : G ⧸ K) :
    push (D := D) K UT (g • q) *
        ((UT (cocycle K g q : G) : Sq T) ⊗ₖ (VD (cocycle K g q) : Sq D)) =
      localAction K VD UT g q * push (D := D) K UT q := by
  simp only [push, localAction, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, ← Matrix.UnitaryGroup.mul_val, ← map_mul,
    representative_cocycle]

/-- Only the old all-input K covariance is a covariance premise. -/
def SubgroupCovariant : Prop :=
  ∀ (k : K) (Y : Sq (S × D)),
    krausLinear F (((US (k : G) : Sq S) ⊗ₖ (VD k : Sq D)) * Y *
        (((US (k : G) : Sq S) ⊗ₖ (VD k : Sq D)))ᴴ) =
      ((UT (k : G) : Sq T) ⊗ₖ (VD k : Sq D)) * krausLinear F Y *
        (((UT (k : G) : Sq T) ⊗ₖ (VD k : Sq D)))ᴴ

omit [K.FiniteIndex] in
theorem branch_covariance (hCov : SubgroupCovariant K US UT VD F)
    (g : G) (q : G ⧸ K) (Y : Sq (S × D)) :
    branch K US UT F (g • q)
        (localAction K VD US g q * Y * (localAction K VD US g q)ᴴ) =
      localAction K VD UT g q * branch K US UT F q Y *
        (localAction K VD UT g q)ᴴ := by
  let Ac := (US (cocycle K g q : G) : Sq S) ⊗ₖ (VD (cocycle K g q) : Sq D)
  let Bc := (UT (cocycle K g q : G) : Sq T) ⊗ₖ (VD (cocycle K g q) : Sq D)
  have hp := pull_action_square K US VD g q
  have hr := push_action_square K UT VD g q
  have hpAdj := congrArg Matrix.conjTranspose hp
  have hrAdj := congrArg Matrix.conjTranspose hr
  simp only [Matrix.conjTranspose_mul] at hpAdj hrAdj
  rw [branch_formula, branch_formula]
  have hx : pull (D := D) K US (g • q) *
      (localAction K VD US g q * Y * (localAction K VD US g q)ᴴ) *
        (pull (D := D) K US (g • q))ᴴ =
      Ac * (pull (D := D) K US q * Y * (pull (D := D) K US q)ᴴ) * Acᴴ := by
    calc
      _ = (pull (D := D) K US (g • q) * localAction K VD US g q) * Y *
          (pull (D := D) K US (g • q) * localAction K VD US g q)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hp]; simp only [Ac, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hx, hCov (cocycle K g q)]
  calc
    _ = (push (D := D) K UT (g • q) * Bc) *
        krausLinear F (pull (D := D) K US q * Y * (pull (D := D) K US q)ᴴ) *
        (push (D := D) K UT (g • q) * Bc)ᴴ := by
      simp only [Bc, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hr]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Includes arbitrary unequal-sector input coherences; X is unrestricted. -/
theorem liftChannel_covariance (hCov : SubgroupCovariant K US UT VD F)
    (g : G) (X : Sq (S × Cat (G ⧸ K) D)) :
    liftChannel K US UT F
        (globalAction K VD US g * X * (globalAction K VD US g)ᴴ) =
      globalAction K VD UT g * liftChannel K US UT F X *
        (globalAction K VD UT g)ᴴ := by
  rw [liftChannel_formula, liftChannel_formula]
  rw [← (cosetPermutation K g).sum_comp
    (fun p => place p (branch K US UT F p
      (block p (globalAction K VD US g * X * (globalAction K VD US g)ᴴ))))]
  simp only [cosetPermutation_apply]
  simp_rw [action_compress, branch_covariance K US UT VD F hCov]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  exact (place_intertwiner _ _ _ _ (action_include K VD UT g q)
    (branch K US UT F q (block q X))).symm

omit [K.FiniteIndex] [Fintype D] in
@[simp] theorem pull_identity : pull (D := D) K US (identityCoset K) = (1 : Sq (S × D)) := by
  simp [pull, representative_identity]

omit [K.FiniteIndex] [Fintype D] in
@[simp] theorem push_identity : push (D := D) K UT (identityCoset K) = (1 : Sq (T × D)) := by
  simp [push, representative_identity]

omit [K.FiniteIndex] in
theorem branch_identity (Y : Sq (S × D)) :
    branch K US UT F (identityCoset K) Y = krausLinear F Y := by
  rw [branch_formula, pull_identity, push_identity]
  simp

theorem liftChannel_place (q : G ⧸ K) (Y : Sq (S × D)) :
    liftChannel K US UT F (place q Y) = place q (branch K US UT F q Y) := by
  rw [liftChannel_formula, Finset.sum_eq_single q]
  · rw [block_place_same]
  · intro p _ hp
    rw [block_place_other p q hp, map_zero]
    simp [place, C126TypedCyclicPhysicalRealization.place]
  · simp

theorem liftChannel_identity_place (Y : Sq (S × D)) :
    liftChannel K US UT F (place (identityCoset K) Y) =
      place (identityCoset K) (krausLinear F Y) := by
  rw [liftChannel_place, branch_identity]

end Physical

section WholeReturn
variable {Q D A : Type} [Fintype Q] [Fintype D] [Fintype A]

/-- The embedding of the retained catalyst basis at the specified coset. -/
def fiberEmbedding (q : Q) : D ↪ Cat Q D where
  toFun a := ⟨q,a⟩
  inj' := by intro a b h; cases h; rfl

omit [Fintype Q] [Fintype D] in
@[simp] theorem fiberEmbedding_apply (q : Q) (a : D) :
    fiberEmbedding (D := D) q a = (⟨q,a⟩ : Cat Q D) := rfl

/-- The state obtained by placing the retained catalyst exclusively at the specified coset. -/
def embedState (q : Q) (tau : Sq D) : Sq (Cat Q D) :=
  inclusion (fiberEmbedding (D := D) q) * tau * (inclusion (fiberEmbedding (D := D) q))ᴴ

omit [Fintype Q] in
theorem embedState_entry (q p r : Q) (tau : Sq D) (a b : D) :
    embedState q tau ⟨p,a⟩ ⟨r,b⟩ =
      if p = q ∧ r = q then tau a b else 0 := by
  classical
  by_cases hp : p = q <;> by_cases hr : r = q <;>
    simp [embedState, inclusion, fiberEmbedding_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, apply_ite, ite_and, eq_comm, hp, hr] <;>
      split_ifs <;> simp_all; aesop

omit [Fintype Q] in
theorem place_entry (q p r : Q) (Y : Sq (A × D)) (s t : A) (a b : D) :
    place q Y (s,⟨p,a⟩) (t,⟨r,b⟩) =
      if p = q ∧ r = q then Y (s,a) (t,b) else 0 := by
  unfold place
  classical
  by_cases hp : p = q
  · subst p
    by_cases hr : r = q
    · subst r
      simp only [and_self, ↓reduceIte]
      exact place_same (B := fun _ : Q => D) q Y s t a b
    · rw [place_other_right (B := fun _ : Q => D) q q r Y s t a b hr]
      simp [hr]
  · rw [place_other_left (B := fun _ : Q => D) q p r Y s t a b hp]
    simp [hp]

omit [Fintype Q] in
theorem tensor_embedState (q : Q) (rho : Sq A) (tau : Sq D) :
    rho ⊗ₖ embedState q tau = place q (rho ⊗ₖ tau) := by
  ext x y
  rcases x with ⟨s,p,a⟩
  rcases y with ⟨t,r,b⟩
  simp only [Matrix.kronecker_apply, embedState_entry, place_entry]
  split_ifs <;> simp

/-- The catalyst marginal obtained by tracing out the left tensor factor. -/
def leftMarginal (Y : Sq (A × D)) : Sq D := fun a b => ∑ s, Y (s,a) (s,b)
/-- The external marginal obtained by tracing out the right tensor factor. -/
def rightMarginal (Y : Sq (A × D)) : Sq A := fun s t => ∑ a, Y (s,a) (t,a)

omit [Fintype Q] in
theorem leftMarginal_place (q : Q) (Y : Sq (A × D)) :
    leftMarginal (place q Y) = embedState q (leftMarginal Y) := by
  ext x y
  rcases x with ⟨p,a⟩
  rcases y with ⟨r,b⟩
  simp only [leftMarginal, place_entry, embedState_entry]
  split_ifs <;> simp

theorem rightMarginal_place (q : Q) (Y : Sq (A × D)) :
    rightMarginal (place q Y) = rightMarginal Y := by
  ext s t
  simp [rightMarginal, Fintype.sum_sigma, place_entry]

theorem embedState_density (q : Q) (tau : Sq D) (hTau : Density tau) :
    Density (embedState q tau) := by
  constructor
  · exact hTau.1.mul_mul_conjTranspose_same (inclusion (fiberEmbedding (D := D) q))
  · change Matrix.trace (inclusion (fiberEmbedding (D := D) q) * tau *
      (inclusion (fiberEmbedding (D := D) q))ᴴ) = 1
    rw [Matrix.trace_mul_cycle, inclusion_isometry]
    simpa only [Matrix.one_mul] using hTau.2

end WholeReturn

section ActualStateConclusion
variable {G S T D I : Type} [Group G]
variable (K : Subgroup G) [K.FiniteIndex]
variable [Fintype S] [Fintype T] [Fintype D] [Fintype I]
/-- The finite coset index used by the state embedding and marginal identities. -/
local instance stateCosetFintype : Fintype (G ⧸ K) := K.fintypeQuotientOfFiniteIndex
variable (US : G →* Matrix.unitaryGroup S ℂ)
variable (UT : G →* Matrix.unitaryGroup T ℂ)
variable (F : I → Rect (T × D) (S × D))

theorem actual_output (rho : Sq S) (tau0 : Sq D) :
    liftChannel K US UT F (rho ⊗ₖ embedState (identityCoset K) tau0) =
      place (identityCoset K) (krausLinear F (rho ⊗ₖ tau0)) := by
  rw [tensor_embedState, liftChannel_identity_place]

/-- Equality of the ENTIRE catalyst matrix, including every old D coherence. -/
theorem whole_return (rho : Sq S) (tau0 : Sq D)
    (hReturn : leftMarginal (krausLinear F (rho ⊗ₖ tau0)) = tau0) :
    leftMarginal
        (liftChannel K US UT F (rho ⊗ₖ embedState (identityCoset K) tau0)) =
      embedState (identityCoset K) tau0 := by
  rw [actual_output, leftMarginal_place, hReturn]

theorem same_emitted_target (rho : Sq S) (tau0 : Sq D) :
    rightMarginal
        (liftChannel K US UT F (rho ⊗ₖ embedState (identityCoset K) tau0)) =
      rightMarginal (krausLinear F (rho ⊗ₖ tau0)) := by
  rw [actual_output, rightMarginal_place]

theorem output_density (hF : Complete F) (rho : Sq S) (tau0 : Sq D)
    (hRho : Density rho) (hTau : Density tau0) :
    Density (liftChannel K US UT F (rho ⊗ₖ embedState (identityCoset K) tau0)) := by
  have hTau' := embedState_density (identityCoset K) tau0 hTau
  constructor
  · exact applyKraus_posSemidef _ _ (hRho.1.kronecker hTau'.1)
  · rw [liftChannel_trace K US UT F hF, Matrix.trace_kronecker, hRho.2, hTau'.2]
    simp

end ActualStateConclusion
end C126NonnormalFiniteIndex

/- Ordinary exact rooted audits for every owned named declaration. -/

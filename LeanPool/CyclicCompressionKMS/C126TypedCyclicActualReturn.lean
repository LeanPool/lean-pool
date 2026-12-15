/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Tactic

/-!
# Typed cyclic branches and exact whole-catalyst return

The unequal-type cyclic branches yield their local actions, assembled
output, whole-catalyst return, and emitted marginal, including m = 0.
The algebraic construction assumes a normalized complex-linear E and a
complex-linear n-copy map F with its output. Physical positivity,
complete positivity, trace preservation, covariance, and probability
integral realization lie outside this algebraic construction.
-/

@[expose] public section

noncomputable section

namespace C126TypedCyclicDraft

open scoped BigOperators

/-- Complex square-matrix entries given as a function of two indices. -/
abbrev Mat (A : Type) := A → A → ℂ

/-- The sum of the diagonal entries. -/
def tr {A : Type} [Fintype A] (x : Mat A) : ℂ := ∑ a, x a a

/-- The tensor product with paired row and column indices. -/
def tensor {A B : Type} (x : Mat A) (y : Mat B) : Mat (A × B) :=
  fun a b => x a.1 b.1 * y a.2 b.2

/-- The marginal obtained by tracing out the left index. -/
def leftTrace {A B : Type} [Fintype A] (x : Mat (A × B)) : Mat B :=
  fun b c => ∑ a, x (a, b) (a, c)

/-- The marginal obtained by tracing out the right index. -/
def rightTrace {A B : Type} [Fintype B] (x : Mat (A × B)) : Mat A :=
  fun a c => ∑ b, x (a, b) (c, b)

theorem tr_tensor {A B : Type} [Fintype A] [Fintype B]
    (x : Mat A) (y : Mat B) : tr (tensor x y) = tr x * tr y := by
  simp only [tr, tensor, Fintype.sum_prod_type]
  calc
    (∑ a, ∑ b, x a a * y b b) = ∑ a, x a a * ∑ b, y b b := by
      apply Finset.sum_congr rfl
      intro a _
      exact (Finset.mul_sum _ _ _).symm
    _ = (∑ a, x a a) * ∑ b, y b b := (Finset.sum_mul _ _ _).symm

theorem leftTrace_tensor {A B : Type} [Fintype A]
    (x : Mat A) (y : Mat B) (b c : B) :
    leftTrace (tensor x y) b c = tr x * y b c := by
  simp [leftTrace, tensor, tr, Finset.sum_mul]

theorem rightTrace_tensor {A B : Type} [Fintype B]
    (x : Mat A) (y : Mat B) (a c : A) :
    rightTrace (tensor x y) a c = x a c * tr y := by
  simp [rightTrace, tensor, tr, Finset.mul_sum]

theorem leftTrace_tensor_one {A B : Type} [Fintype A]
    (x : Mat A) (y : Mat B) (hx : tr x = 1) :
    leftTrace (tensor x y) = y := by
  funext b c
  rw [leftTrace_tensor, hx, one_mul]

theorem rightTrace_tensor_one {A B : Type} [Fintype B]
    (x : Mat A) (y : Mat B) (hy : tr y = 1) :
    rightTrace (tensor x y) = x := by
  funext a c
  rw [rightTrace_tensor, hy, mul_one]

/- Empty tensor power is the one-dimensional unit, never the empty type. -/
/-- The recursively paired basis for a tensor power, with a single index at power zero. -/
def Basis (A : Type) : ℕ → Type
  | 0 => PUnit
  | k + 1 => A × Basis A k

/-- The finite basis instance obtained by iterating the product with the one-copy basis. -/
@[instance_reducible]
def basisFintype (A : Type) [Fintype A] :
    (k : ℕ) → Fintype (Basis A k)
  | 0 => by
      change Fintype PUnit
      infer_instance
  | k + 1 => by
      change Fintype (A × Basis A k)
      letI : Fintype (Basis A k) := basisFintype A k
      infer_instance

instance instBasisFintype (A : Type) [Fintype A] (k : ℕ) :
    Fintype (Basis A k) := basisFintype A k

/-- The tensor power of a matrix in the recursively paired basis. -/
def power {A : Type} (x : Mat A) : (k : ℕ) → Mat (Basis A k)
  | 0 => fun _ _ => 1
  | k + 1 => tensor x (power x k)

theorem tr_power {A : Type} [Fintype A] (x : Mat A)
    (hx : tr x = 1) (k : ℕ) : tr (power x k) = 1 := by
  induction k with
  | zero =>
      change (∑ _ : PUnit, (1 : ℂ)) = 1
      simp
  | succ k ih =>
      change tr (tensor x (power x k)) = 1
      rw [tr_tensor, hx, ih, one_mul]

/- Entrywise expectation API. No positivity/integral existence is postulated.
For a genuine q law, supply a linear realization on the needed entries. -/
/-- The matrix obtained by applying the given linear expectation to each entry. -/
def mix {Q A : Type} (E : (Q → ℂ) →ₗ[ℂ] ℂ) (f : Q → Mat A) : Mat A :=
  fun a b => E (fun q => f q a b)

theorem tr_mix {Q A : Type} [Fintype A]
    (E : (Q → ℂ) →ₗ[ℂ] ℂ) (f : Q → Mat A) :
    tr (mix E f) = E (fun q => tr (f q)) := by
  unfold tr mix
  calc
    (∑ a, E (fun q => f q a a)) = E (∑ a, fun q => f q a a) :=
      (map_sum E (fun a => fun q => f q a a) Finset.univ).symm
    _ = _ := by congr 1; funext q; simp

theorem leftTrace_mix {Q A B : Type} [Fintype A]
    (E : (Q → ℂ) →ₗ[ℂ] ℂ) (f : Q → Mat (A × B)) :
    leftTrace (mix E f) = mix E (fun q => leftTrace (f q)) := by
  funext b c
  unfold leftTrace mix
  calc
    (∑ a, E (fun q => f q (a, b) (a, c))) =
        E (∑ a, fun q => f q (a, b) (a, c)) :=
      (map_sum E (fun a => fun q => f q (a, b) (a, c)) Finset.univ).symm
    _ = _ := by congr 1; funext q; simp

theorem rightTrace_mix {Q A B : Type} [Fintype B]
    (E : (Q → ℂ) →ₗ[ℂ] ℂ) (f : Q → Mat (A × B)) :
    rightTrace (mix E f) = mix E (fun q => rightTrace (f q)) := by
  funext a c
  unfold rightTrace mix
  calc
    (∑ b, E (fun q => f q (a, b) (c, b))) =
        E (∑ b, fun q => f q (a, b) (c, b)) :=
      (map_sum E (fun b => fun q => f q (a, b) (c, b)) Finset.univ).symm
    _ = _ := by congr 1; funext q; simp

theorem mix_constant {Q A : Type} (E : (Q → ℂ) →ₗ[ℂ] ℂ)
    (hE : E (fun _ => 1) = 1) (x : Mat A) :
    mix E (fun _ => x) = x := by
  funext a b
  change E (fun _ => x a b) = x a b
  calc
    E (fun _ => x a b) = E ((x a b) • (fun _ : Q => (1 : ℂ))) := by
      congr 1
      funext q
      simp
    _ = (x a b) * E (fun _ => 1) := by
      simpa only [smul_eq_mul] using E.map_smul (x a b) (fun _ : Q => (1 : ℂ))
    _ = x a b := by rw [hE, mul_one]

theorem tensor_mix {Q A B : Type} (E : (Q → ℂ) →ₗ[ℂ] ℂ)
    (x : Mat A) (f : Q → Mat B) :
    tensor x (mix E f) = mix E (fun q => tensor x (f q)) := by
  funext a b
  change x a.1 b.1 * E (fun q => f q a.2 b.2) =
    E (fun q => x a.1 b.1 * f q a.2 b.2)
  calc
    _ = E ((x a.1 b.1) • (fun q => f q a.2 b.2)) :=
      (E.map_smul (x a.1 b.1) (fun q => f q a.2 b.2)).symm
    _ = _ := rfl

/- Coordinate permutation on its entire matrix algebra, not only a state. -/
/-- The matrix obtained by relabelling both indices along the equivalence. -/
def relabel {A B : Type} (e : A ≃ B) (x : Mat A) : Mat B :=
  fun a b => x (e.symm a) (e.symm b)

/-- The complex-linear map that relabels the row and column indices. -/
def relabelLinear {A B : Type} (e : A ≃ B) : Mat A →ₗ[ℂ] Mat B where
  toFun := relabel e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem relabel_mix {Q A B : Type} (E : (Q → ℂ) →ₗ[ℂ] ℂ)
    (e : A ≃ B) (f : Q → Mat A) :
    relabel e (mix E f) = mix E (fun q => relabel e (f q)) := rfl

/- Ordinary branch with k stored source factors and r+1 stored targets.
S and T have unrelated types and unrelated dimensions. -/
/-- The reshuffling that adds the input source coordinate to its stored copies and emits the first
stored target coordinate. -/
def shuffle (S T : Type) (k r : ℕ) :
    (S × (Basis S k × Basis T (r + 1))) ≃
      (T × (Basis S (k + 1) × Basis T r)) where
  toFun x := (x.2.2.1, ((x.1, x.2.1), x.2.2.2))
  invFun y := (y.2.1.1, (y.2.1.2, (y.1, y.2.2)))
  left_inv := by rintro ⟨s, ss, t, tt⟩; rfl
  right_inv := by rintro ⟨t, ⟨s, ss⟩, tt⟩; rfl

theorem shuffle_atom {S T : Type} (rho : Mat S) (theta : Mat T)
    (k r : ℕ) :
    relabel (shuffle S T k r)
      (tensor rho (tensor (power rho k) (power theta (r + 1)))) =
    tensor theta (tensor (power rho (k + 1)) (power theta r)) := by
  funext x y
  rcases x with ⟨t, ⟨s, ss⟩, tt⟩
  rcases y with ⟨u, ⟨v, vv⟩, uu⟩
  change rho s v * (power rho k ss vv *
      (theta t u * power theta r tt uu)) =
    theta t u * ((rho s v * power rho k ss vv) * power theta r tt uu)
  ring

theorem ordinary_mixture {Q S T : Type} (E : (Q → ℂ) →ₗ[ℂ] ℂ)
    (rho : Mat S) (theta : Q → Mat T) (k r : ℕ) :
    relabel (shuffle S T k r)
      (tensor rho (mix E (fun q => tensor (power rho k)
        (power (theta q) (r + 1))))) =
    mix E (fun q => tensor (theta q)
      (tensor (power rho (k + 1)) (power (theta q) r))) := by
  rw [tensor_mix, relabel_mix]
  apply congrArg (mix E)
  funext q
  exact shuffle_atom rho (theta q) k r

/- Last branch has only unit identifications around the actual n-copy F. -/
/-- The equivalence gathering the source input and stored source copies into one tensor-power index.
-/
def gather (S T : Type) (m : ℕ) :
    (S × (Basis S m × Basis T 0)) ≃ Basis S (m + 1) where
  toFun x := (x.1, x.2.1)
  invFun x := (x.1, (x.2, PUnit.unit))
  left_inv := by rintro ⟨s, ss, u⟩; cases u; rfl
  right_inv := by rintro ⟨s, ss⟩; rfl

/-- The equivalence emitting the first target index, with the remaining copies and the empty source
factor stored in the catalyst. -/
def split (S T : Type) (m : ℕ) :
    Basis T (m + 1) ≃ (T × (Basis S 0 × Basis T m)) where
  toFun x := (x.1, (PUnit.unit, x.2))
  invFun x := (x.1, x.2.2)
  left_inv := by rintro ⟨t, tt⟩; rfl
  right_inv := by rintro ⟨t, u, tt⟩; cases u; rfl

/-- The final branch that gathers all source copies, applies the tensor-power map, and splits off
one target copy. -/
def lastBranch {S T : Type} (m : ℕ)
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1))) :
    Mat (S × (Basis S m × Basis T 0)) →ₗ[ℂ]
      Mat (T × (Basis S 0 × Basis T m)) :=
  (relabelLinear (split S T m)).comp
    (F.comp (relabelLinear (gather S T m)))

theorem gather_input {S T : Type} (rho : Mat S) (m : ℕ) :
    relabel (gather S T m)
      (tensor rho (tensor (power rho m) (fun _ _ : Basis T 0 => 1))) =
    power rho (m + 1) := by
  funext x y
  change rho x.1 y.1 * (power rho m x.2 y.2 * 1) =
    rho x.1 y.1 * power rho m x.2 y.2
  simp

theorem split_power {S T : Type} (rho : Mat S) (theta : Mat T) (m : ℕ) :
    relabel (split S T m) (power theta (m + 1)) =
    tensor theta (tensor (power rho 0) (power theta m)) := by
  funext x y
  change theta x.1 y.1 * power theta m x.2.2 y.2.2 =
    theta x.1 y.1 * (1 * power theta m x.2.2 y.2.2)
  simp

theorem last_branch_value {Q S T : Type} (E : (Q → ℂ) →ₗ[ℂ] ℂ)
    (hE : E (fun _ => 1) = 1) (rho : Mat S) (theta : Q → Mat T)
    (m : ℕ) (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hF : F (power rho (m + 1)) =
      mix E (fun q => power (theta q) (m + 1))) :
    lastBranch m F
      (tensor rho (tensor (power rho m)
        (mix E (fun q => power (theta q) 0)))) =
    mix E (fun q => tensor (theta q)
      (tensor (power rho 0) (power (theta q) m))) := by
  have hzero : mix E (fun q => power (theta q) 0) =
      (fun _ _ : Basis T 0 => (1 : ℂ)) := by
    exact mix_constant E hE (fun _ _ : Basis T 0 => (1 : ℂ))
  rw [hzero]
  change relabel (split S T m)
    (F (relabel (gather S T m)
      (tensor rho (tensor (power rho m) (fun _ _ : Basis T 0 => 1))))) = _
  rw [gather_input, hF, relabel_mix]
  apply congrArg (mix E)
  funext q
  exact split_power rho (theta q) m

/- For n=m+1 the actual catalyst block bases. -/
/-- The basis of a catalyst sector with `j` source copies and `m - j` target copies. -/
abbrev Sector (S T : Type) (m : ℕ) (j : Fin (m + 1)) :=
  Basis S j.val × Basis T (m - j.val)

/-- The product of the source and target tensor powers in a single catalyst sector. -/
def atom {S T : Type} (rho : Mat S) (theta : Mat T)
    (m : ℕ) (j : Fin (m + 1)) : Mat (Sector S T m j) :=
  tensor (power rho j.val) (power theta (m - j.val))

theorem tr_atom {S T : Type} [Fintype S] [Fintype T]
    (rho : Mat S) (theta : Mat T) (hrho : tr rho = 1) (htheta : tr theta = 1)
    (m : ℕ) (j : Fin (m + 1)) : tr (atom rho theta m j) = 1 := by
  rw [atom, tr_tensor, tr_power rho hrho, tr_power theta htheta, one_mul]

/-- The averaged product state in one catalyst sector. -/
def catBlock {Q S T : Type} (E : (Q → ℂ) →ₗ[ℂ] ℂ)
    (rho : Mat S) (theta : Q → Mat T) (m : ℕ) (j : Fin (m + 1)) :=
  mix E (fun q => atom rho (theta q) m j)

/-- The averaged state of an emitted target copy together with one catalyst sector. -/
def jointBlock {Q S T : Type} (E : (Q → ℂ) →ₗ[ℂ] ℂ)
    (rho : Mat S) (theta : Q → Mat T) (m : ℕ) (j : Fin (m + 1)) :=
  mix E (fun q => tensor (theta q) (atom rho (theta q) m j))

theorem tr_catBlock {Q S T : Type} [Fintype S] [Fintype T]
    (E : (Q → ℂ) →ₗ[ℂ] ℂ) (hE : E (fun _ => 1) = 1)
    (rho : Mat S) (theta : Q → Mat T) (hrho : tr rho = 1)
    (htheta : ∀ q, tr (theta q) = 1) (m : ℕ) (j : Fin (m + 1)) :
    tr (catBlock E rho theta m j) = 1 := by
  unfold catBlock
  rw [tr_mix]
  have h : (fun q => tr (atom rho (theta q) m j)) = (fun _ => (1 : ℂ)) := by
    funext q
    exact tr_atom rho (theta q) hrho (htheta q) m j
  rw [h]
  exact hE

theorem local_return {Q S T : Type} [Fintype T]
    (E : (Q → ℂ) →ₗ[ℂ] ℂ) (rho : Mat S) (theta : Q → Mat T)
    (htheta : ∀ q, tr (theta q) = 1) (m : ℕ) (j : Fin (m + 1)) :
    leftTrace (jointBlock E rho theta m j) = catBlock E rho theta m j := by
  unfold jointBlock catBlock
  rw [leftTrace_mix]
  apply congrArg (mix E)
  funext q
  exact leftTrace_tensor_one (theta q) (atom rho (theta q) m j) (htheta q)

theorem local_emission {Q S T : Type} [Fintype S] [Fintype T]
    (E : (Q → ℂ) →ₗ[ℂ] ℂ) (rho : Mat S) (theta : Q → Mat T)
    (hrho : tr rho = 1) (htheta : ∀ q, tr (theta q) = 1)
    (m : ℕ) (j : Fin (m + 1)) :
    rightTrace (jointBlock E rho theta m j) = mix E theta := by
  unfold jointBlock
  rw [rightTrace_mix]
  apply congrArg (mix E)
  funext q
  exact rightTrace_tensor_one (theta q) (atom rho (theta q) m j)
    (tr_atom rho (theta q) hrho (htheta q) m j)

/- Actual full matrices including off-diagonal flag entries, set to zero. -/
/-- The block-diagonal matrix assembled from a family of sector matrices. -/
def diagonal {K : Type} {B : K → Type} (a : ∀ j, Mat (B j)) :
    Mat (Sigma B) := by
  classical
  exact fun ⟨j, x⟩ ⟨k, y⟩ => if h : j = k then a k (h ▸ x) y else 0

/-- The block-diagonal joint matrix with an external index and a sector label. -/
def jointDiagonal {K T : Type} {B : K → Type}
    (a : ∀ j, Mat (T × B j)) : Mat (T × Sigma B) := by
  classical
  exact fun ⟨t, ⟨j, x⟩⟩ ⟨u, ⟨k, y⟩⟩ =>
    if h : j = k then a k (t, h ▸ x) (u, y) else 0

theorem leftTrace_jointDiagonal {K T : Type} [Fintype T] {B : K → Type}
    (a : ∀ j, Mat (T × B j)) :
    leftTrace (jointDiagonal a) = diagonal (fun j => leftTrace (a j)) := by
  classical
  funext x y
  rcases x with ⟨j, x⟩
  rcases y with ⟨k, y⟩
  by_cases h : j = k
  · subst k
    simp [leftTrace, jointDiagonal, diagonal]
  · simp [leftTrace, jointDiagonal, diagonal, h]

theorem rightTrace_jointDiagonal {K T : Type} [Fintype K] {B : K → Type}
    [∀ j, Fintype (B j)] (a : ∀ j, Mat (T × B j)) (t u : T) :
    rightTrace (jointDiagonal a) t u = ∑ j, rightTrace (a j) t u := by
  classical
  simp [rightTrace, jointDiagonal, Fintype.sum_sigma]

theorem leftTrace_scale {A B : Type} [Fintype A] (w : ℂ) (x : Mat (A × B)) :
    leftTrace (fun a b => w * x a b) = fun a b => w * leftTrace x a b := by
  funext a b
  simp [leftTrace, Finset.mul_sum]

theorem rightTrace_scale {A B : Type} [Fintype B]
    (w : ℂ) (x : Mat (A × B)) (a b : A) :
    rightTrace (fun c d => w * x c d) a b = w * rightTrace x a b := by
  simp [rightTrace, Finset.mul_sum]

theorem whole_flag_return {K T : Type} [Fintype T] {B : K → Type}
    (w : ℂ) (a : ∀ j, Mat (T × B j)) (b : ∀ j, Mat (B j))
    (h : ∀ j, leftTrace (a j) = b j) :
    leftTrace (fun x y => w * jointDiagonal a x y) =
      fun x y => w * diagonal b x y := by
  rw [leftTrace_scale, leftTrace_jointDiagonal]
  have hab : (fun j => leftTrace (a j)) = b := funext h
  rw [hab]

theorem whole_flag_emission {K T : Type} [Fintype K] {B : K → Type}
    [∀ j, Fintype (B j)] (w : ℂ) (a : ∀ j, Mat (T × B j)) (eta : Mat T)
    (h : ∀ j, rightTrace (a j) = eta) (t u : T) :
    rightTrace (fun x y => w * jointDiagonal a x y) t u =
      w * ((Fintype.card K : ℂ) * eta t u) := by
  rw [rightTrace_scale, rightTrace_jointDiagonal]
  simp_rw [h]
  simp [nsmul_eq_mul]

/-- The catalyst index made up of the cyclic flag and its corresponding sector index. -/
abbrev Cat (S T : Type) (m : ℕ) := (j : Fin (m + 1)) × Sector S T m j

/-- The catalyst state with equal weight on every cyclic flag sector. -/
def tau {Q S T : Type} (E : (Q → ℂ) →ₗ[ℂ] ℂ)
    (rho : Mat S) (theta : Q → Mat T) (m : ℕ) : Mat (Cat S T m) :=
  fun x y => ((m + 1 : ℕ) : ℂ)⁻¹ * diagonal (catBlock E rho theta m) x y

/-- The joint emitted and catalyst state with equal weight on every cyclic flag sector. -/
def omega {Q S T : Type} (E : (Q → ℂ) →ₗ[ℂ] ℂ)
    (rho : Mat S) (theta : Q → Mat T) (m : ℕ) : Mat (T × Cat S T m) :=
  fun x y => ((m + 1 : ℕ) : ℂ)⁻¹ * jointDiagonal (jointBlock E rho theta m) x y

theorem exact_entire_catalyst {Q S T : Type} [Fintype T]
    (E : (Q → ℂ) →ₗ[ℂ] ℂ) (rho : Mat S) (theta : Q → Mat T)
    (htheta : ∀ q, tr (theta q) = 1) (m : ℕ) :
    leftTrace (omega E rho theta m) = tau E rho theta m := by
  exact whole_flag_return (((m + 1 : ℕ) : ℂ)⁻¹)
    (jointBlock E rho theta m) (catBlock E rho theta m)
    (local_return E rho theta htheta m)

theorem exact_emitted_target {Q S T : Type} [Fintype S] [Fintype T]
    (E : (Q → ℂ) →ₗ[ℂ] ℂ) (rho : Mat S) (theta : Q → Mat T)
    (hrho : tr rho = 1) (htheta : ∀ q, tr (theta q) = 1) (m : ℕ) :
    rightTrace (omega E rho theta m) = mix E theta := by
  funext t u
  have hn : (((m + 1 : ℕ) : ℂ)) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero m
  calc
    rightTrace (omega E rho theta m) t u =
        (((m + 1 : ℕ) : ℂ)⁻¹) *
          ((Fintype.card (Fin (m + 1)) : ℂ) * mix E theta t u) :=
      whole_flag_emission (((m + 1 : ℕ) : ℂ)⁻¹)
        (jointBlock E rho theta m) (mix E theta)
        (local_emission E rho theta hrho htheta m) t u
    _ = mix E theta t u := by
      rw [Fintype.card_fin, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/- Global flag-dephased map on arbitrary matrices, including coherences.
`previous` is a flag permutation; branches are indexed by OUTPUT flag.
CP/TP/covariance of this map are proved in the companion hand proof, not here. -/
/-- The joint input block selected by a single flag value. -/
def compress {K S : Type} {B : K → Type} (X : Mat (S × Sigma B))
    (j : K) : Mat (S × B j) :=
  fun x y => X (x.1, ⟨j, x.2⟩) (y.1, ⟨j, y.2⟩)

/-- The joint output assembled by applying each local branch to its predecessor input block. -/
def fullChannel {K S T : Type} {B : K → Type} (previous : K ≃ K)
    (branch : ∀ j, Mat (S × B (previous j)) →ₗ[ℂ] Mat (T × B j))
    (X : Mat (S × Sigma B)) : Mat (T × Sigma B) :=
  jointDiagonal (fun j => branch j (compress X (previous j)))

/-- The joint input with the cross-sector blocks set to zero. -/
def dephaseInput {K S : Type} {B : K → Type} (X : Mat (S × Sigma B)) :
    Mat (S × Sigma B) := jointDiagonal (fun j => compress X j)

theorem compress_dephaseInput {K S : Type} {B : K → Type}
    (X : Mat (S × Sigma B)) (j : K) :
    compress (dephaseInput X) j = compress X j := by
  classical
  funext x y
  simp [compress, dephaseInput, jointDiagonal]

theorem fullChannel_dephases {K S T : Type} {B : K → Type}
    (previous : K ≃ K)
    (branch : ∀ j, Mat (S × B (previous j)) →ₗ[ℂ] Mat (T × B j))
    (X : Mat (S × Sigma B)) :
    fullChannel previous branch (dephaseInput X) = fullChannel previous branch X := by
  unfold fullChannel
  apply congrArg jointDiagonal
  funext j
  rw [compress_dephaseInput]

theorem compress_product {K S : Type} {B : K → Type}
    (rho : Mat S) (w : ℂ) (b : ∀ j, Mat (B j)) (j : K) :
    compress (tensor rho (fun x y => w * diagonal b x y)) j =
      fun x y => w * tensor rho (b j) x y := by
  classical
  funext x y
  simp [compress, tensor, diagonal]
  ring

theorem jointDiagonal_scale {K T : Type} {B : K → Type}
    (w : ℂ) (a : ∀ j, Mat (T × B j)) :
    jointDiagonal (fun j => fun x y => w * a j x y) =
      fun x y => w * jointDiagonal a x y := by
  classical
  funext x y
  rcases x with ⟨t, j, x⟩
  rcases y with ⟨u, k, y⟩
  by_cases h : j = k
  · subst k
    simp [jointDiagonal]
  · simp [jointDiagonal, h]

/- This assembly theorem takes local action, never desired marginal return.
For physical cycling, instantiate previous(0)=last and previous(j+1)=j.
Use ordinary_mixture for j+1 and last_branch_value for 0. The exact finite-
index dependent casts in this instantiation remain a stated formal join. -/
theorem assembled_output {K S T : Type} {B : K → Type}
    (previous : K ≃ K)
    (branch : ∀ j, Mat (S × B (previous j)) →ₗ[ℂ] Mat (T × B j))
    (rho : Mat S) (w : ℂ) (b : ∀ j, Mat (B j))
    (xi : ∀ j, Mat (T × B j))
    (action : ∀ j, branch j (tensor rho (b (previous j))) = xi j) :
    fullChannel previous branch
        (tensor rho (fun x y => w * diagonal b x y)) =
      fun x y => w * jointDiagonal xi x y := by
  unfold fullChannel
  have hb : (fun j => branch j (compress
      (tensor rho (fun x y => w * diagonal b x y)) (previous j))) =
      (fun j => fun x y => w * xi j x y) := by
    funext j
    rw [compress_product]
    change branch j (w • tensor rho (b (previous j))) = w • xi j
    rw [map_smul, action j]
  rw [hb]
  exact jointDiagonal_scale w xi

end C126TypedCyclicDraft




/-!
## Fixed-total cyclic instantiation

The explicit branches below instantiate the algebraic return and marginal
identities. Physical channel and integral results use separate arguments.
-/
namespace C126TypedCyclicDraft

/-- The predecessor flag with wraparound from zero to `m`. -/
def previousFn (m : ℕ) (j : Fin (m + 1)) : Fin (m + 1) :=
  if h : j.val = 0 then ⟨m, by omega⟩
  else ⟨j.val - 1, by have := j.isLt; omega⟩

/-- The successor flag with wraparound from `m` to zero. -/
def nextFn (m : ℕ) (j : Fin (m + 1)) : Fin (m + 1) :=
  if h : j.val = m then ⟨0, by omega⟩
  else ⟨j.val + 1, by have := j.isLt; omega⟩

/- Both inverse laws are proved, including m=0. -/
/-- The cyclic permutation of flags given by taking their predecessor. -/
def cyclicPrevious (m : ℕ) : Fin (m + 1) ≃ Fin (m + 1) where
  toFun := previousFn m
  invFun := nextFn m
  left_inv j := by
    apply Fin.ext
    by_cases hz : j.val = 0
    · simp [previousFn, nextFn, hz]
    · have hp : j.val - 1 ≠ m := by have := j.isLt; omega
      simp [previousFn, nextFn, hz, hp]; omega
  right_inv j := by
    apply Fin.ext
    by_cases hl : j.val = m
    · simp [nextFn, previousFn, hl]
    · simp [nextFn, previousFn, hl]

@[simp] theorem cyclicPrevious_zero (m : ℕ) :
    cyclicPrevious m (0 : Fin (m + 1)) = Fin.last m := by
  apply Fin.ext
  simp [cyclicPrevious, previousFn]

@[simp] theorem cyclicPrevious_succ (m : ℕ) (k : Fin m) :
    cyclicPrevious m k.succ = k.castSucc := by
  apply Fin.ext
  simp [cyclicPrevious, previousFn]

@[simp] theorem cyclicPrevious_symm_last (m : ℕ) :
    (cyclicPrevious m).symm (Fin.last m) = (0 : Fin (m + 1)) := by
  apply Fin.ext
  simp [cyclicPrevious, nextFn]

@[simp] theorem cyclicPrevious_symm_castSucc (m : ℕ) (k : Fin m) :
    (cyclicPrevious m).symm k.castSucc = k.succ := by
  apply Fin.ext
  have hk : k.val ≠ m := by have := k.isLt; omega
  simp [cyclicPrevious, nextFn, hk]

theorem cyclicPrevious_singleton (j : Fin (0 + 1)) :
    cyclicPrevious 0 j = j := by
  apply Fin.ext
  simp [cyclicPrevious, previousFn]

/- The k<m bound, encoded by Fin m, is essential to subtraction. -/
theorem remaining_succ (m : ℕ) (k : Fin m) :
    m - k.val = (m - (k.val + 1)) + 1 := by
  have := k.isLt
  omega

/- Equality transports neither identify S with T nor add nontrivial factors. -/
/-- The basis equivalence that changes the target tensor count along an equality. -/
def castTargetCount (S T : Type) (k : ℕ) {a b : ℕ} (h : a = b) :
    (S × (Basis S k × Basis T a)) ≃
      (S × (Basis S k × Basis T b)) := by
  cases h
  exact Equiv.refl _

theorem castTargetCount_mixture {Q S T : Type}
    (E : (Q → ℂ) →ₗ[ℂ] ℂ) (rho : Mat S) (theta : Q → Mat T)
    (k : ℕ) {a b : ℕ} (h : a = b) :
    relabel (castTargetCount S T k h)
      (tensor rho (mix E (fun q =>
        tensor (power rho k) (power (theta q) a)))) =
      tensor rho (mix E (fun q =>
        tensor (power rho k) (power (theta q) b))) := by
  cases h
  rfl

/-- The linear transport of the joint input matrix along an equality of sector labels. -/
def inputReindex {K S : Type} {B : K → Type} {i j : K} (h : i = j) :
    Mat (S × B i) →ₗ[ℂ] Mat (S × B j) := by
  cases h
  exact LinearMap.id

theorem inputReindex_product {K S : Type} {B : K → Type}
    {i j : K} (h : i = j) (rho : Mat S) (b : ∀ k, Mat (B k)) :
    inputReindex (B := B) h (tensor rho (b i)) = tensor rho (b j) := by
  cases h
  rfl

/- Output k+1 has input k. The first coordinate map changes the count's
spelling; the second is the actual unequal-type tensor shuffle. -/
/-- The ordinary shift branch that stores one additional source copy and emits one target copy. -/
def ordinaryAt (S T : Type) (m : ℕ) (k : Fin m) :
    Mat (S × Sector S T m k.castSucc) →ₗ[ℂ]
      Mat (T × Sector S T m k.succ) :=
  (relabelLinear (shuffle S T k.val (m - (k.val + 1)))).comp
    (relabelLinear (castTargetCount S T k.val (remaining_succ m k)))

theorem ordinaryAt_value {Q S T : Type}
    (E : (Q → ℂ) →ₗ[ℂ] ℂ) (rho : Mat S) (theta : Q → Mat T)
    (m : ℕ) (k : Fin m) :
    ordinaryAt S T m k
      (tensor rho (catBlock E rho theta m k.castSucc)) =
      jointBlock E rho theta m k.succ := by
  change relabel (shuffle S T k.val (m - (k.val + 1)))
      (relabel (castTargetCount S T k.val (remaining_succ m k))
        (tensor rho (mix E (fun q =>
          tensor (power rho k.val) (power (theta q) (m - k.val)))))) =
    mix E (fun q => tensor (theta q)
      (tensor (power rho (k.val + 1))
        (power (theta q) (m - (k.val + 1)))))
  rw [castTargetCount_mixture]
  exact ordinary_mixture E rho theta k.val (m - (k.val + 1))

/- Output zero uses the actual m+1-copy F via inherited gather/F/split. -/
/-- The wraparound branch applying the tensor-power map between the last and first sectors. -/
def finalAt (S T : Type) (m : ℕ)
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1))) :
    Mat (S × Sector S T m (Fin.last m)) →ₗ[ℂ]
      Mat (T × Sector S T m (0 : Fin (m + 1))) :=
  (lastBranch m F).comp
    (relabelLinear (castTargetCount S T m (Nat.sub_self m)))

theorem finalAt_value {Q S T : Type}
    (E : (Q → ℂ) →ₗ[ℂ] ℂ) (hE : E (fun _ => 1) = 1)
    (rho : Mat S) (theta : Q → Mat T) (m : ℕ)
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hF : F (power rho (m + 1)) =
      mix E (fun q => power (theta q) (m + 1))) :
    finalAt S T m F
      (tensor rho (catBlock E rho theta m (Fin.last m))) =
      jointBlock E rho theta m (0 : Fin (m + 1)) := by
  change lastBranch m F
      (relabel (castTargetCount S T m (Nat.sub_self m))
        (tensor rho (mix E (fun q =>
          tensor (power rho m) (power (theta q) (m - m)))))) =
    mix E (fun q => tensor (theta q)
      (tensor (power rho 0) (power (theta q) m)))
  rw [castTargetCount_mixture]
  rw [← tensor_mix E (power rho m) (fun q => power (theta q) 0)]
  exact last_branch_value E hE rho theta m F hF

/- These actual branches depend only on S,T,m,F, not on rho,theta,E or
any output/return identity. Fin.cases is dependent in the output index. -/
/-- The family of local branches indexed by their destination flag. -/
def cyclicBranch {S T : Type} (m : ℕ)
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1))) :
    ∀ j : Fin (m + 1),
      Mat (S × Sector S T m (cyclicPrevious m j)) →ₗ[ℂ]
        Mat (T × Sector S T m j) :=
  Fin.cases
    ((finalAt S T m F).comp
      (inputReindex (B := Sector S T m) (cyclicPrevious_zero m)))
    (fun k => (ordinaryAt S T m k).comp
      (inputReindex (B := Sector S T m) (cyclicPrevious_succ m k)))

/- Every local action is derived; none is a supplied premise. -/
theorem cyclicBranch_action {Q S T : Type}
    (E : (Q → ℂ) →ₗ[ℂ] ℂ) (hE : E (fun _ => 1) = 1)
    (rho : Mat S) (theta : Q → Mat T) (m : ℕ)
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hF : F (power rho (m + 1)) =
      mix E (fun q => power (theta q) (m + 1)))
    (j : Fin (m + 1)) :
    cyclicBranch m F j
      (tensor rho (catBlock E rho theta m (cyclicPrevious m j))) =
      jointBlock E rho theta m j := by
  refine Fin.cases ?_ (fun k => ?_) j
  · change finalAt S T m F
        (inputReindex (B := Sector S T m) (cyclicPrevious_zero m)
          (tensor rho (catBlock E rho theta m (cyclicPrevious m 0)))) =
      jointBlock E rho theta m (0 : Fin (m + 1))
    rw [inputReindex_product]
    exact finalAt_value E hE rho theta m F hF
  · change ordinaryAt S T m k
        (inputReindex (B := Sector S T m) (cyclicPrevious_succ m k)
          (tensor rho (catBlock E rho theta m (cyclicPrevious m k.succ)))) =
      jointBlock E rho theta m k.succ
    rw [inputReindex_product]
    exact ordinaryAt_value E rho theta m k

/- The inherited fullChannel is an algebraic matrix function. Its name
does not encode physical CP, TP, or covariance. -/
/-- The cyclic channel obtained from the predecessor permutation and the local branches. -/
def actualCyclicMap {S T : Type} (m : ℕ)
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (X : Mat (S × Cat S T m)) : Mat (T × Cat S T m) :=
  fullChannel (cyclicPrevious m) (cyclicBranch m F) X

theorem actualCyclicMap_output {Q S T : Type}
    (E : (Q → ℂ) →ₗ[ℂ] ℂ) (hE : E (fun _ => 1) = 1)
    (rho : Mat S) (theta : Q → Mat T) (m : ℕ)
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hF : F (power rho (m + 1)) =
      mix E (fun q => power (theta q) (m + 1))) :
    actualCyclicMap m F (tensor rho (tau E rho theta m)) =
      omega E rho theta m := by
  exact assembled_output (cyclicPrevious m) (cyclicBranch m F)
    rho (((m + 1 : ℕ) : ℂ)⁻¹) (catBlock E rho theta m)
    (jointBlock E rho theta m) (cyclicBranch_action E hE rho theta m F hF)

theorem actualCyclicMap_entire_return {Q S T : Type} [Fintype T]
    (E : (Q → ℂ) →ₗ[ℂ] ℂ) (hE : E (fun _ => 1) = 1)
    (rho : Mat S) (theta : Q → Mat T)
    (htheta : ∀ q, tr (theta q) = 1) (m : ℕ)
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hF : F (power rho (m + 1)) =
      mix E (fun q => power (theta q) (m + 1))) :
    leftTrace (actualCyclicMap m F (tensor rho (tau E rho theta m))) =
      tau E rho theta m := by
  rw [actualCyclicMap_output E hE rho theta m F hF]
  exact exact_entire_catalyst E rho theta htheta m

theorem actualCyclicMap_emitted_target {Q S T : Type}
    [Fintype S] [Fintype T]
    (E : (Q → ℂ) →ₗ[ℂ] ℂ) (hE : E (fun _ => 1) = 1)
    (rho : Mat S) (theta : Q → Mat T) (hrho : tr rho = 1)
    (htheta : ∀ q, tr (theta q) = 1) (m : ℕ)
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hF : F (power rho (m + 1)) =
      mix E (fun q => power (theta q) (m + 1))) :
    rightTrace (actualCyclicMap m F (tensor rho (tau E rho theta m))) =
      mix E theta := by
  rw [actualCyclicMap_output E hE rho theta m F hF]
  exact exact_emitted_target E rho theta hrho htheta m

end C126TypedCyclicDraft

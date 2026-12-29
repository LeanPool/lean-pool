/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module

public import LeanPool.DeligneDrinfeld.Coefficients
public import LeanPool.DeligneDrinfeld.SolutionCategories

/-!
Copied from openai/math, commit 25d68c0,
`lean/OAI/Algebra/Drinfeld/RealBraid.lean` (Apache-2.0).
Modified for Lean Pool: module paths, the `OAI` namespace prefix removed, Mathlib imports made
explicit, style.
-/

@[expose] public section


noncomputable section

namespace RealDeligneDrinfeld.BraidSix

export DeligneDrinfeld.BraidSix (total matrix Relations bf dK eL aM eM fM dP cP fP matrix_self
  matrix_symm matrix_disjoint_0 matrix_disjoint_1 matrix_disjoint_2 matrix_disjoint_3
  matrix_disjoint matrix_three_0 matrix_three_1 matrix_three_2 matrix_three_3 matrix_three)

end RealDeligneDrinfeld.BraidSix

namespace RealDeligneDrinfeld.T4Basic
open BraidSix

/-- The edge generator joining strands zero and one. -/
def a : T4 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.a (R := ℝ)

/-- The edge generator joining strands one and two. -/
def b : T4 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.b (R := ℝ)

/-- The edge generator joining strands two and three. -/
def c : T4 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.c (R := ℝ)

/-- The edge generator joining strands zero and two. -/
def d : T4 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.d (R := ℝ)

/-- The edge generator joining strands one and three. -/
def e : T4 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.e (R := ℝ)

/-- The edge generator joining strands zero and three. -/
def f : T4 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.f (R := ℝ)

theorem induction {P : T4 → Prop} (hz : P 0) (ht : ∀ i j, P (t i j))
    (ha : ∀ p q, P p → P q → P (p + q)) (hs : ∀ (r : ℝ) p, P p → P (r • p))
    (hl : ∀ p q, P p → P q → P ⁅p, q⁆) (p : T4) : P p :=
  DeligneDrinfeld.ScalarBraid.T4Basic.induction hz ht ha hs hl p

theorem hom_ext {M : Type*} [LieRing M] [LieAlgebra ℝ M] {F G : T4 →ₗ⁅ℝ⁆ M}
    (h : ∀ i j, F (t i j) = G (t i j)) : F=G :=
  DeligneDrinfeld.ScalarBraid.T4Basic.hom_ext h

theorem matrix_t (i j : Fin 4) : matrix a b c d e f i j=t i j :=
  DeligneDrinfeld.ScalarBraid.T4Basic.matrix_t i j

theorem central_a : ⁅a,total a b c d e f⁆=0 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.central_a (R := ℝ)

theorem central_b : ⁅b,total a b c d e f⁆=0 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.central_b (R := ℝ)

theorem central_c : ⁅c,total a b c d e f⁆=0 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.central_c (R := ℝ)

theorem central_d : ⁅d,total a b c d e f⁆=0 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.central_d (R := ℝ)

theorem central_e : ⁅e,total a b c d e f⁆=0 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.central_e (R := ℝ)

theorem central_f : ⁅f,total a b c d e f⁆=0 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.central_f (R := ℝ)

theorem central (p : T4) : ⁅total a b c d e f,p⁆=0 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.central p

theorem relations : Relations a b c d e f :=
  DeligneDrinfeld.ScalarBraid.T4Basic.relations (R := ℝ)

end RealDeligneDrinfeld.T4Basic

namespace RealDeligneDrinfeld.TangentBraid

export DeligneDrinfeld.TangentBraid (Data crossing inner_pair commute_lie va vb vc vd ve vf
  vd_tangent bC ve_tangent gauge_difference crossing_de velocity_K velocity_L velocity_b velocity_c
  velocity_total ja jb jc jd je jf relations)

end RealDeligneDrinfeld.TangentBraid

namespace RealDeligneDrinfeld.TriangleSolutions
variable {M : Type} [LieRing M] [LieAlgebra ℝ M]
variable {n : ℕ} {q : L} (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n)
variable (u v w : M) (hu : ⁅u, u + v + w⁆ = 0) (hv : ⁅v, u + v + w⁆ = 0)

omit [LieAlgebra ℝ M] in
include hu hv in
theorem third : ⁅w,u+v+w⁆=0 :=
  DeligneDrinfeld.ScalarBraid.TriangleSolutions.third u v w hu hv
include hqn hn hu hv in
theorem shift_u : eval u w q=eval u (-u-v) q :=
  DeligneDrinfeld.ScalarBraid.TriangleSolutions.shift_u hqn hn u v w hu hv
include hqn hn hu hv in
theorem shift_v : eval v w q=eval v (-u-v) q :=
  DeligneDrinfeld.ScalarBraid.TriangleSolutions.shift_v hqn hn u v w hu hv
include hq hqn hn hu hv in
theorem cyclic : eval u v q+eval v w q=eval u w q :=
  DeligneDrinfeld.ScalarBraid.TriangleSolutions.cyclic hq hqn hn u v w hu hv
include hq hqn hn hu hv in
theorem special : ⁅v,eval u v q⁆+⁅w,eval u v q+eval v w q⁆=0 :=
  DeligneDrinfeld.ScalarBraid.TriangleSolutions.special hq hqn hn u v w hu hv
    (Differentiation.special_identity hq hqn hn v u)

end RealDeligneDrinfeld.TriangleSolutions

namespace RealDeligneDrinfeld.T4SolutionData
open T4Basic

/-- The evaluation at the first and second edge generators used in the braid comparison. -/
def A (q : L) : T4 :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.A q

/-- The evaluation with the two sums of edge generators on the middle pentagon insertion. -/
def B (q : L) : T4 :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.B q

/-- The evaluation at the adjacent second and third edge generators. -/
def C (q : L) : T4 :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.C q

/-- The evaluation at the sum of the fourth and second edges and at the third edge. -/
def D (q : L) : T4 :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.D q

/-- The evaluation at the first edge and the sum of the second and fifth edges. -/
def E (q : L) : T4 :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.E q

/-- The auxiliary evaluation at the second and fourth edge generators. -/
def H (q : L) : T4 :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.H q

/-- The auxiliary evaluation at the third and fifth edge generators. -/
def I (q : L) : T4 :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.I q

/-- The auxiliary evaluation at the second and fifth edge generators. -/
def J (q : L) : T4 :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.J q

/-- The auxiliary evaluation at the sum of the first two edges and at the fifth edge. -/
def P (q : L) : T4 :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.P q

/-- The auxiliary evaluation at the fourth edge and the sum of the second and third edges. -/
def Q (q : L) : T4 :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.Q q

theorem pentagon {q : L} (hq : q ∈ W) : D q+E q=A q+B q+C q :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.pentagon hq

theorem permuted {q : L} (hq : q ∈ W) : P q+Q q= -H q+B q+J q :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.permuted hq

theorem data {n : ℕ} {q : L} (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) :
    TangentBraid.Data a b c d e f (A q) (B q) (C q) (D q) (E q)
      (H q) (I q) (J q) (P q) (Q q) :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.data
    hq hqn hn (Differentiation.special_identity hq hqn hn)

end RealDeligneDrinfeld.T4SolutionData

namespace RealDeligneDrinfeld.T4Derivation
open T4Basic T4SolutionData FreeDerivations TangentBraid
variable {n : ℕ} {q : L}

/-- The matrix of four-strand chord generators with their assigned tangent velocities. -/
def jets (q : L) : Fin 4 → Fin 4 → Jet ℝ T4 :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.jets q

@[simp] theorem jets_base (q : L) (i j : Fin 4) : (jets q i j).base=t i j :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.jets_base q i j

/-- The Lie homomorphism lifting the braid presentation into tangent jets. -/
def lift (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) : T4 →ₗ⁅ℝ⁆ Jet ℝ T4 :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.lift (T4SolutionData.data hq hqn hn)

@[simp] theorem lift_t (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) (i j : Fin 4) :
    lift hq hqn hn (t i j)=jets q i j :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.lift_t (T4SolutionData.data hq hqn hn) i j

@[simp] theorem lift_base (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) (p : T4) :
    (lift hq hqn hn p).base=p :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.lift_base (T4SolutionData.data hq hqn hn) p

/-- The Lie derivation obtained by taking the velocity of the tangent lift. -/
def derivation (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) : LieDerivation ℝ T4 T4 :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.derivation (T4SolutionData.data hq hqn hn)

@[simp] theorem derivation_t (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) (i j : Fin 4) :
    derivation hq hqn hn (t i j)=(jets q i j).velocity :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.derivation_t (T4SolutionData.data hq hqn hn) i j

@[simp] theorem derivation_a (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) : derivation hq hqn hn a=
    0 :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.derivation_a (T4SolutionData.data hq hqn hn)
@[simp] theorem derivation_b (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) : derivation hq hqn hn b=
    ⁅b,A q⁆ :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.derivation_b (T4SolutionData.data hq hqn hn)
@[simp] theorem derivation_c (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) : derivation hq hqn hn c=
    ⁅c,T4SolutionData.D q⁆ :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.derivation_c (T4SolutionData.data hq hqn hn)
@[simp] theorem derivation_d (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) : derivation hq hqn hn d=
    -⁅b,A q⁆ :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.derivation_d (T4SolutionData.data hq hqn hn)
@[simp] theorem derivation_e (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) :
    derivation hq hqn hn e=⁅b+e,T4SolutionData.D q+E q⁆-⁅b,A q⁆ :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.derivation_e (T4SolutionData.data hq hqn hn)
@[simp] theorem derivation_f (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) :
    derivation hq hqn hn f= -⁅c,T4SolutionData.D q⁆-(⁅b+e,T4SolutionData.D q+E q⁆-⁅b,A q⁆) :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.derivation_f (T4SolutionData.data hq hqn hn)

end RealDeligneDrinfeld.T4Derivation

namespace RealDeligneDrinfeld.GaugeCompatibility
open DeligneDrinfeld.CategoryGauge

theorem intertwine {M : Type*} [LieRing M] [LieAlgebra ℝ M]
    (D : LieDerivation ℝ M M) (q : L) (a b : M)
    (hx : D a = 0) (hy : D b = ⁅b, eval a b q⁆) (p : L) :
    D (eval a b p)=eval a b (derivation q p) :=
  DeligneDrinfeld.ScalarCategory.GaugeCompatibility.intertwine (derivation q) D q a b
    (D_x q) (D_y q) hx hy p

theorem compatible {M N O P : Type*} [LieRing M] [LieAlgebra ℝ M]
    [LieRing N] [LieAlgebra ℝ N] (g : Data ℝ M O) (k : Data ℝ N P)
    (F : M →ₗ⁅ℝ⁆ N) (f : O → P) (K : N)
    (hh : ∀ p, k.h (f p) = F (g.h p) + K)
    (hd : ∀ z, k.d (F z) + ⁅K, F z⁆ = F (g.d z)) : Compatible F f g k :=
  DeligneDrinfeld.ScalarCategory.GaugeCompatibility.compatible g k F f K hh hd

end RealDeligneDrinfeld.GaugeCompatibility

namespace RealDeligneDrinfeld.ThreeSolutionCategory
open CategoricalValues DeligneDrinfeld.CategoryGauge

/-- The three-object action and gauge attached to a real free Lie element. -/
def data (q : L) : Data ℝ L (Fin 3) :=
  DeligneDrinfeld.ScalarCategory.ThreeSolutionCategory.data (derivation q) q

@[simp] theorem loop_zero (q : L) : loop (data q) 0=derivation q :=
  DeligneDrinfeld.ScalarCategory.ThreeSolutionCategory.loop_zero (derivation q) q

@[simp] theorem value (q : L) : unit (data q) 0 1=q :=
  DeligneDrinfeld.ScalarCategory.ThreeSolutionCategory.value (derivation q) q

theorem anti {q : L} (hq : q ∈ W) : swapLie q= -q :=
  eq_neg_of_add_eq_zero_right hq.1

theorem rotating_anti {q : L} (hq : q ∈ W) : swapLie (rotateLie q)=q+rotateLie q :=
  DeligneDrinfeld.ScalarCategory.ThreeSolutionCategory.rotating_anti (anti hq) hq.2.1

theorem rotating_twice {q : L} (hq : q ∈ W) : rotateLie (q+rotateLie q)= -q :=
  DeligneDrinfeld.ScalarCategory.ThreeSolutionCategory.rotating_twice hq.2.1

theorem swap {q : L} (hq : q ∈ W) : Compatible swapLie swapObjects (data q) (data q) :=
  DeligneDrinfeld.ScalarCategory.ThreeSolutionCategory.swap (d := derivation q)
    (D_x q) (D_y q) (anti hq) hq.2.1

theorem rotate {n : ℕ} {q : L} (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) :
    Compatible rotateLie rotateObjects (data q) (data q) := by
  have hs : ⁅x,q⁆=⁅-x-y,rotateLie q⁆ := by
    have hh := Differentiation.special_identity hq hqn hn x y
    have hanti : eval y x q= -q := anti hq
    rw [hanti,lie_neg] at hh
    exact neg_add_eq_zero.mp hh
  exact DeligneDrinfeld.ScalarCategory.ThreeSolutionCategory.rotate (d := derivation q)
    (D_x q) (D_y q) hq.2.1 hs

end RealDeligneDrinfeld.ThreeSolutionCategory

namespace RealDeligneDrinfeld.FourSolutionCategory
open T4Basic T4SolutionData DeligneDrinfeld.CategoryGauge
variable {n : ℕ} {q : L}

/-- The five-object action and gauge attached to a homogeneous real solution of weight above
two.
-/
def data (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) : Data ℝ T4 (Fin 5) :=
  DeligneDrinfeld.ScalarCategory.FourSolutionCategory.data (T4SolutionData.data hq hqn hn)

theorem edge (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) (X Y : T4) (s t : Fin 5)
    (hu : unit (data hq hqn hn) s t = eval X Y q)
    (hx : loop (data hq hqn hn) s X = 0)
    (hy : loop (data hq hqn hn) s Y = ⁅Y, eval X Y q⁆) :
    EdgeCompatible (eval X Y) 0 1 s t (ThreeSolutionCategory.data q) (data hq hqn hn) :=
  DeligneDrinfeld.ScalarCategory.FourSolutionCategory.edge (T4SolutionData.data hq hqn hn)
    (source := derivation q) (D_x q) (D_y q) X Y s t hu hx hy

theorem AB (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) :
    EdgeCompatible (eval a b) 0 1 0 1 (ThreeSolutionCategory.data q) (data hq hqn hn) :=
  DeligneDrinfeld.ScalarCategory.FourSolutionCategory.AB (T4SolutionData.data hq hqn hn)
    (source := derivation q) (D_x q) (D_y q)

theorem AD (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) :
    EdgeCompatible (eval (d+b) c) 0 1 0 3 (ThreeSolutionCategory.data q) (data hq hqn hn) :=
  DeligneDrinfeld.ScalarCategory.FourSolutionCategory.AD (T4SolutionData.data hq hqn hn)
    (source := derivation q) (D_x q) (D_y q)

theorem DE (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) :
    EdgeCompatible (eval a (b+e)) 0 1 3 4 (ThreeSolutionCategory.data q) (data hq hqn hn) :=
  DeligneDrinfeld.ScalarCategory.FourSolutionCategory.DE (T4SolutionData.data hq hqn hn)
    (source := derivation q) (D_x q) (D_y q)

theorem BC (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) :
    EdgeCompatible (eval (a+d) (e+c)) 0 1 1 2 (ThreeSolutionCategory.data q) (data hq hqn hn) :=
  DeligneDrinfeld.ScalarCategory.FourSolutionCategory.BC (T4SolutionData.data hq hqn hn)
    (source := derivation q) (D_x q) (D_y q)

theorem CE (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) :
    EdgeCompatible (eval b c) 0 1 2 4 (ThreeSolutionCategory.data q) (data hq hqn hn) :=
  DeligneDrinfeld.ScalarCategory.FourSolutionCategory.CE (T4SolutionData.data hq hqn hn)
    (source := derivation q) (D_x q) (D_y q)

end RealDeligneDrinfeld.FourSolutionCategory

namespace RealDeligneDrinfeld.CategoricalValues
open DeligneDrinfeld.CategoryGauge

/-- The real categorical witness constructed from a homogeneous solution of weight above two. -/
def ofSolution {n : ℕ} {q : L} (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) : Witness where
  three := ThreeSolutionCategory.data q
  four := FourSolutionCategory.data hq hqn hn
  swap := ThreeSolutionCategory.swap hq
  rotate := ThreeSolutionCategory.rotate hq hqn hn
  kill_x := by simp [ThreeSolutionCategory.loop_zero,derivation_apply]
  kill_y := by
    simp only [loop_apply,ThreeSolutionCategory.data,Matrix.cons_val_one,Matrix.cons_val_zero,
      derivation_apply,D_y,←lie_skew y q]
    abel
  AD := FourSolutionCategory.AD hq hqn hn
  DE := FourSolutionCategory.DE hq hqn hn
  AB := FourSolutionCategory.AB hq hqn hn
  BC := FourSolutionCategory.BC hq hqn hn
  CE := FourSolutionCategory.CE hq hqn hn

@[simp] theorem value_ofSolution {n : ℕ} {q : L} (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) :
    value (ofSolution hq hqn hn)=q := ThreeSolutionCategory.value q

end RealDeligneDrinfeld.CategoricalValues

end

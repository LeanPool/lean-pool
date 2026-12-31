/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module

public import LeanPool.DeligneDrinfeld.BraidCore
public import LeanPool.DeligneDrinfeld.Coefficients

/-!
# Solution categories over a scalar ring

Extracted from the rational and real copies in openai/math (commit 25d68c0, Apache-2.0).
-/

@[expose] public section

noncomputable section

namespace DeligneDrinfeld.ScalarCategory

open DeligneDrinfeld.CategoryGauge

variable {R : Type*} [CommRing R]

local notation "Free" => FreeLieAlgebra R Bool
local notation "x" => BaseChangeEquations.x (R := R)
local notation "y" => BaseChangeEquations.y (R := R)
local notation "eval" => BaseChangeEquations.eval (R := R)

/-- The permutation exchanging the first two objects of the three-object category. -/
def swapObjects : Fin 3 → Fin 3 := ![1,0,2]

/-- The cyclic permutation of the three objects. -/
def rotateObjects : Fin 3 → Fin 3 := ![1,2,0]

/-- The free Lie homomorphism interchanging the two generators. -/
def swapLie : Free →ₗ⁅R⁆ Free := eval y x

/-- The substitution sending the ordered generators to `y` and `-x-y`. -/
def rotateLie : Free →ₗ⁅R⁆ Free := eval y (-x - y)

theorem rotate_squared : (rotateLie (R := R)).comp rotateLie = eval (-x - y) x := by
  apply FreeLieAlgebra.hom_ext
  intro i
  cases i
  · simp [rotateLie,BaseChangeEquations.eval,BaseChangeEquations.x,BaseChangeEquations.y]
  · simp [rotateLie,BaseChangeEquations.eval,BaseChangeEquations.x,BaseChangeEquations.y]
    abel

namespace GaugeCompatibility

theorem intertwine {M : Type*} [LieRing M] [LieAlgebra R M]
    (source : LieDerivation R Free Free) (D : LieDerivation R M M) (q : Free) (a b : M)
    (hx_source : source x = 0) (hy_source : source y = ⁅y, q⁆)
    (hx : D a = 0) (hy : D b = ⁅b, eval a b q⁆) (p : Free) :
    D (eval a b p)=eval a b (source p) := by
  induction p using freeLie_induction with
  | h0 => simp only [map_zero]
  | hg i =>
    cases i
    · change D (eval a b x)=eval a b (source x)
      simp only [BaseChangeEquations.eval_x,hx_source,map_zero,hx]
    · change D (eval a b y)=eval a b (source y)
      simp only [BaseChangeEquations.eval_y,hy_source,LieHom.map_lie,hy]
  | ha p r hp hr => simp only [map_add,hp,hr]
  | hs s p hp => simp only [map_smul,hp]
  | hl p r hp hr => simp only [LieHom.map_lie,LieDerivation.apply_lie_eq_add,map_add,hp,hr]

theorem compatible {M N O P : Type*} [LieRing M] [LieAlgebra R M]
    [LieRing N] [LieAlgebra R N] (g : Data R M O) (k : Data R N P)
    (F : M →ₗ⁅R⁆ N) (f : O → P) (K : N)
    (hh : ∀ p, k.h (f p) = F (g.h p) + K)
    (hd : ∀ z, k.d (F z) + ⁅K, F z⁆ = F (g.d z)) : Compatible F f g k := by
  constructor
  · intro p q
    simp only [unit,hh,map_sub]
    abel
  · intro p z
    simp only [loop_apply,hh,add_lie,map_add,LieHom.map_lie]
    rw [←hd z]
    abel

end GaugeCompatibility

namespace ThreeSolutionCategory

/-- The three-object gauge of a two-generator Lie polynomial and its derivation. -/
abbrev data (d : LieDerivation R Free Free) (q : Free) : Data R Free (Fin 3) :=
  ⟨d,![0,q,q+rotateLie q]⟩

theorem loop_zero (d : LieDerivation R Free Free) (q : Free) : loop (data d q) 0 = d := by
  ext p
  simp [loop_apply,data]
theorem value (d : LieDerivation R Free Free) (q : Free) : unit (data d q) 0 1 = q := by
  simp [unit]

theorem rotating_anti {q : Free} (ha : swapLie q = -q)
    (hc : q + rotateLie q + eval (-x - y) x q = 0) : swapLie (rotateLie q) = q + rotateLie q := by
  have hs := congrArg (eval (-x - y) x) ha
  change eval (-x - y) x (eval y x q) = _ at hs
  rw [BaseChangeEquations.map_eval,map_neg,BaseChangeEquations.eval_x,
    BaseChangeEquations.eval_y] at hs
  change eval y x (eval y (-x - y) q)=_
  rw [BaseChangeEquations.map_eval,BaseChangeEquations.eval_y,map_sub,map_neg,
    BaseChangeEquations.eval_x,BaseChangeEquations.eval_y,show -y - x = -x - y by abel,hs]
  exact (eq_neg_of_add_eq_zero_left hc).symm

theorem rotating_twice {q : Free} (hc : q + rotateLie q + eval (-x - y) x q = 0) :
    rotateLie (q + rotateLie q) = -q := by
  rw [map_add]
  have hsq := LieHom.congr_fun rotate_squared q
  change rotateLie (rotateLie q)=eval (-x - y) x q at hsq
  rw [hsq]
  exact eq_neg_of_add_eq_zero_right (by simpa only [add_assoc] using hc)

theorem swap {d : LieDerivation R Free Free} {q : Free} (hx : d x = 0) (hy : d y = ⁅y, q⁆)
    (ha : swapLie q = -q) (hc : q + rotateLie q + eval (-x - y) x q = 0) :
    Compatible swapLie swapObjects (data d q) (data d q) := by
  apply GaugeCompatibility.compatible (data d q) (data d q) swapLie swapObjects q
  · intro i
    fin_cases i
    · simp [swapObjects]
    · change 0=swapLie q+q
      rw [ha,neg_add_cancel]
    · change q+rotateLie q=swapLie (q+rotateLie q)+q
      rw [map_add,ha,rotating_anti ha hc]
      abel
  · intro p
    have hh := GaugeCompatibility.intertwine d (loop (data d q) 1) q y x hx hy
      (by
        simp only [loop_apply,data,hy,Matrix.cons_val_one,Matrix.cons_val_zero]
        rw [←lie_skew y q]
        abel)
      (by
        simp only [loop_apply,data,hx,zero_add,Matrix.cons_val_one,
          Matrix.cons_val_zero]
        change ⁅q,x⁆=⁅x,swapLie q⁆
        rw [ha,lie_neg,←lie_skew x q,neg_neg]) p
    simpa only [loop_apply,data,Matrix.cons_val_one,Matrix.cons_val_zero,swapLie,rotateLie] using hh

theorem rotate {d : LieDerivation R Free Free} {q : Free} (hx : d x = 0) (hy : d y = ⁅y, q⁆)
    (hc : q + rotateLie q + eval (-x - y) x q = 0) (hs : ⁅x, q⁆ = ⁅-x - y, rotateLie q⁆) :
    Compatible rotateLie rotateObjects (data d q) (data d q) := by
  apply GaugeCompatibility.compatible (data d q) (data d q) rotateLie rotateObjects q
  · intro i
    fin_cases i
    · simp [rotateObjects]
    · change q+rotateLie q=rotateLie q+q
      exact add_comm _ _
    · change 0=rotateLie (q+rotateLie q)+q
      rw [rotating_twice hc,neg_add_cancel]
  · intro p
    have hh := GaugeCompatibility.intertwine d (loop (data d q) 1) q y (-x - y) hx hy
      (by
        simp only [loop_apply,data,hy,Matrix.cons_val_one,Matrix.cons_val_zero]
        rw [←lie_skew y q]
        abel)
      (by
        simp only [loop_apply,data,Matrix.cons_val_one,Matrix.cons_val_zero,map_sub,map_neg,
          hx,hy,zero_add]
        change -⁅q,x⁆-(⁅y,q⁆+⁅q,y⁆)=⁅-x - y,rotateLie q⁆
        rw [←hs,←lie_skew x q,←lie_skew y q]
        abel) p
    simpa only [loop_apply,data,Matrix.cons_val_one,Matrix.cons_val_zero,swapLie,rotateLie] using hh

end ThreeSolutionCategory

namespace FourSolutionCategory
open ScalarBraid ScalarBraid.T4Basic ScalarBraid.T4SolutionData

local notation "Four" => ScalarBraid.T4 R
local notation "a" => ScalarBraid.T4Basic.a (R := R)
local notation "b" => ScalarBraid.T4Basic.b (R := R)
local notation "c" => ScalarBraid.T4Basic.c (R := R)
local notation "d" => ScalarBraid.T4Basic.d (R := R)
local notation "e" => ScalarBraid.T4Basic.e (R := R)
local notation "f" => ScalarBraid.T4Basic.f (R := R)

/-- The five-object gauge of a polynomial satisfying the tangent braid relations.
-/
abbrev data {q : FreeLieAlgebra R Bool} (hd : Conditions (R := R) q) : Data R Four (Fin 5) :=
  ⟨ScalarBraid.T4Derivation.derivation hd,
    ![0,A q,A q+B q,T4SolutionData.D q,T4SolutionData.D q+E q]⟩

theorem edge {q : FreeLieAlgebra R Bool} {source : LieDerivation R Free Free}
    (hd : Conditions (R := R) q) (hx_source : source x = 0) (hy_source : source y = ⁅y, q⁆)
    (X Y : Four) (s t : Fin 5)
    (hu : unit (data hd) s t = eval X Y q)
    (hx : loop (data hd) s X = 0)
    (hy : loop (data hd) s Y = ⁅Y, eval X Y q⁆) :
    EdgeCompatible (eval X Y) 0 1 s t
      (ThreeSolutionCategory.data source q) (data hd) := by
  constructor
  · rw [ThreeSolutionCategory.value]; exact hu
  · intro p
    rw [ThreeSolutionCategory.loop_zero]
    exact GaugeCompatibility.intertwine source _ q X Y hx_source hy_source hx hy p

theorem AB {q : FreeLieAlgebra R Bool} {source : LieDerivation R Free Free}
    (hd : Conditions (R := R) q) (hx_source : source x = 0) (hy_source : source y = ⁅y, q⁆) :
    EdgeCompatible (eval a b) 0 1 0 1 (ThreeSolutionCategory.data source q) (data hd) := by
  apply edge hd hx_source hy_source
  · simp [unit,A]
  · simp [data,loop_apply,ScalarBraid.T4Derivation.derivation_a]
  · simp [data,loop_apply,A,ScalarBraid.T4Derivation.derivation_b]

theorem AD {q : FreeLieAlgebra R Bool} {source : LieDerivation R Free Free}
    (hd : Conditions (R := R) q) (hx_source : source x = 0) (hy_source : source y = ⁅y, q⁆) :
    EdgeCompatible (eval (d+b) c) 0 1 0 3 (ThreeSolutionCategory.data source q) (data hd) := by
  apply edge hd hx_source hy_source
  · simp [unit,T4SolutionData.D]
  · simp only [data,loop_apply,Matrix.cons_val_zero,zero_lie,add_zero,map_add,
      ScalarBraid.T4Derivation.derivation_d,ScalarBraid.T4Derivation.derivation_b,neg_add_cancel]
  · simp [data,loop_apply,T4SolutionData.D,ScalarBraid.T4Derivation.derivation_c]

theorem DE {q : FreeLieAlgebra R Bool} {source : LieDerivation R Free Free}
    (hd : Conditions (R := R) q) (hx_source : source x = 0) (hy_source : source y = ⁅y, q⁆) :
    EdgeCompatible (eval a (b+e)) 0 1 3 4 (ThreeSolutionCategory.data source q) (data hd) := by
  apply edge hd hx_source hy_source
  · simp [unit,E]
  · rw [loop_apply]
    change ScalarBraid.T4Derivation.derivation hd a+⁅T4SolutionData.D q,a⁆=0
    rw [ScalarBraid.T4Derivation.derivation_a,zero_add]
    exact commute_symm hd.aD
  · rw [loop_apply]
    change ScalarBraid.T4Derivation.derivation hd (b+e)+⁅T4SolutionData.D q,b+e⁆ =
      ⁅b+e,E q⁆
    rw [map_add,ScalarBraid.T4Derivation.derivation_b,
      ScalarBraid.T4Derivation.derivation_e,lie_add,
      ←lie_skew (b+e) (T4SolutionData.D q)]
    abel

theorem BC {q : FreeLieAlgebra R Bool} {source : LieDerivation R Free Free}
    (hd : Conditions (R := R) q) (hx_source : source x = 0) (hy_source : source y = ⁅y, q⁆) :
    EdgeCompatible (eval (a+d) (e+c)) 0 1 1 2
      (ThreeSolutionCategory.data source q) (data hd) := by
  apply edge hd hx_source hy_source
  · simp [unit,B]
  · rw [loop_apply]
    change ScalarBraid.T4Derivation.derivation hd (a+d)+⁅A q,a+d⁆=0
    rw [map_add,ScalarBraid.T4Derivation.derivation_a,
      ScalarBraid.T4Derivation.derivation_d,zero_add]
    calc
      _= -⁅a+b+d,A q⁆ := by
        simp only [add_lie,lie_add]; rw [←lie_skew a (A q),←lie_skew d (A q)]; abel
      _=0 := by rw [hd.KA,neg_zero]
  · rw [loop_apply]
    change ScalarBraid.T4Derivation.derivation hd (e+c)+⁅A q,e+c⁆=⁅e+c,B q⁆
    rw [map_add,ScalarBraid.T4Derivation.derivation_e,ScalarBraid.T4Derivation.derivation_c]
    have hl := TangentBraid.velocity_L hd
    change ⁅b,A q⁆+⁅c,T4SolutionData.D q⁆+(⁅b+e,T4SolutionData.D q+E q⁆-⁅b,A q⁆)=
      ⁅b+c+e,A q+B q⁆ at hl
    calc
      _=(⁅b,A q⁆+⁅c,T4SolutionData.D q⁆+(⁅b+e,T4SolutionData.D q+E q⁆-⁅b,A q⁆))-⁅b,A q⁆+⁅A q,
                                                                                         e+c⁆ := by
        abel
      _=⁅b+c+e,A q+B q⁆-⁅b,A q⁆+⁅A q,e+c⁆ := by rw [hl]
      _=⁅e+c,B q⁆ := by
        simp only [add_lie,lie_add]
        rw [hd.bB,←lie_skew e (A q),←lie_skew c (A q)]
        abel

theorem CE {q : FreeLieAlgebra R Bool} {source : LieDerivation R Free Free}
    (hd : Conditions (R := R) q) (hx_source : source x = 0) (hy_source : source y = ⁅y, q⁆) :
    EdgeCompatible (eval b c) 0 1 2 4 (ThreeSolutionCategory.data source q) (data hd) := by
  apply edge hd hx_source hy_source
  · change (T4SolutionData.D q+E q)-(A q+B q)=C q
    rw [hd.pentagon]
    abel
  · rw [loop_apply]
    change ScalarBraid.T4Derivation.derivation hd b+⁅A q+B q,b⁆=0
    rw [ScalarBraid.T4Derivation.derivation_b,add_lie,←lie_skew b (A q),commute_symm hd.bB]
    abel
  · rw [loop_apply]
    change ScalarBraid.T4Derivation.derivation hd c+⁅A q+B q,c⁆=⁅c,C q⁆
    rw [ScalarBraid.T4Derivation.derivation_c]
    have hc := TangentBraid.velocity_c hd
    change ⁅c,T4SolutionData.D q⁆=⁅c,A q+B q⁆+⁅c,C q⁆ at hc
    rw [hc,←lie_skew c (A q+B q)]
    abel

end FourSolutionCategory

end DeligneDrinfeld.ScalarCategory

end

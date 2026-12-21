/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Direct.Cross
public import LeanPool.OrdinaryChowla.Pair.Cofactor
public import LeanPool.OrdinaryChowla.Pair.Statement
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.NiltestBasepointNormalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparison -/

@[expose] public section
noncomputable section

/-! ## Center -/

section

open Finset
namespace Chowla.Pair

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open Levels Direct StepDrop Terminal MarkedGraph Real
open scoped TensorProduct BigOperators ComplexConjugate

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d : ℕ} (G : Geometry s d)

/-- Project a lifted group element before reduction modulo the lattice. -/
def see (i : Bool) : (square G).RealGroup →* G.model.RealGroup :=
  NilpotentLieBCHGroup.realificationMap
    (hnil := (square G).filtration.lowerCentralSeries_eq_bot)
    (hM := G.model.filtration.lowerCentralSeries_eq_bot)
    (liePiEval (M := fun _ : Bool => G.L) i)

/-- Lift a central translation on just one coordinate. -/
def put (i : Bool) (z : G.model.RealGroup) : (square G).RealGroup :=
  ⟨(LinearMap.single ℚ (fun _ : Bool => G.L) i).baseChange ℝ z.coord⟩

theorem see_put (i : Bool) (z : G.model.RealGroup) : see G i (put G i z) = z := by
  apply NilpotentLieBCHGroup.ext
  change realificationLieHom (liePiEval (M := fun _ : Bool => G.L) i)
    ((LinearMap.single ℚ (fun _ : Bool => G.L) i).baseChange ℝ z.coord) = z.coord
  generalize z.coord = v
  induction v using TensorProduct.inductionOn with
  | tmul r x =>
    change r ⊗ₜ[ℚ] ((Pi.single i x : Bool → G.L) i) = r ⊗ₜ[ℚ] x
    rw [Pi.single_eq_same]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem see_other {i j : Bool} (hij : j ≠ i) (z : G.model.RealGroup) :
    see G j (put G i z) = 1 := by
  apply NilpotentLieBCHGroup.ext
  change realificationLieHom (liePiEval (M := fun _ : Bool => G.L) j)
    ((LinearMap.single ℚ (fun _ : Bool => G.L) i).baseChange ℝ z.coord) = 0
  generalize z.coord = v
  induction v using TensorProduct.inductionOn with
  | tmul r x =>
    change r ⊗ₜ[ℚ] ((Pi.single i x : Bool → G.L) j) = 0
    rw [Pi.single_eq_of_ne hij, TensorProduct.tmul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

theorem coordinate_ext {g g' : (square G).RealGroup}
    (h : ∀ i, see G i g = see G i g') : g = g' := by
  have proj (v : ℝ ⊗[ℚ] (Bool → G.L)) (i : Bool) :
      TensorProduct.piRight ℚ ℝ ℝ (fun _ : Bool => G.L) v i =
        realificationLieHom (liePiEval (M := fun _ : Bool => G.L) i) v := by
    induction v using TensorProduct.inductionOn with
    | tmul r x => rfl
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  apply NilpotentLieBCHGroup.ext
  apply (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Bool => G.L)).injective
  funext i
  rw [proj, proj]
  exact congrArg (fun x : G.model.RealGroup => x.coord) (h i)

theorem put_commute (i : Bool) (z : G.model.RealGroup) (hz : ∀ x, Commute z x)
    (x : (square G).RealGroup) : Commute (put G i z) x := by
  apply coordinate_ext G
  intro j
  rw [map_mul, map_mul]
  by_cases h : j = i
  · subst j
    rw [see_put]
    exact hz _
  · rw [see_other G h, one_mul, mul_one]

theorem put_mem (i : Bool) (K : LieSubalgebra ℚ (Bool → G.L))
    (hK : ∀ x : G.L, x ∈ LieAlgebra.center ℚ G.L → (Pi.single i x : Bool → G.L) ∈ K)
    (z : G.model.RealGroup)
    (hz : z.coord ∈ (LieAlgebra.center ℚ G.L).toSubmodule.baseChange ℝ) :
    (put G i z).coord ∈ realificationLieSubalgebra K := by
  have hm : (LieAlgebra.center ℚ G.L).toSubmodule.baseChange ℝ ≤
      (K.toSubmodule.baseChange ℝ).comap
        ((LinearMap.single ℚ (fun _ : Bool => G.L) i).baseChange ℝ) := by
    rw [Submodule.baseChange_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.tmul_mem_baseChange_of_mem 1 (show Pi.single i x ∈ K.toSubmodule from hK x hx)
  exact hm hz

/-- The nontrivial vertical character at either endpoint rules out the
corresponding rational coordinate center in the comparison subgroup.
No relation is needed between the two characters. -/
theorem central_excludes {A D : Nil G} (hA : VerticalTest A) (hD : VerticalTest D)
    (K : LieSubalgebra ℚ (Bool → G.L))
    (view : Bool → (square G).Space → G.model.Space)
    (hview : ∀ i z x, view i (z • x) = see G i z • view i x)
    (F : (square G).Space → ℂ)
    (hF : ∀ x, F x = A.observable (view false x) * star (D.observable (view true x)))
    (hAvoid : ∀ z : (square G).RealGroup, z.coord ∈ realificationLieSubalgebra K →
      (∀ x, Commute z x) → ∀ c : ℂ, (∀ x, F (z • x) = c * F x) → c = 1) :
    Excludes K := by
  intro i hK
  cases i with
  | false =>
    obtain ⟨z, hz, hz', c, hc, he⟩ := hA
    apply hc
    apply hAvoid (put G false z) (put_mem G false K hK z hz) (put_commute G false z hz')
    intro x
    rw [hF, hF, hview, hview, see_put, see_other G (by decide : true ≠ false), one_smul, he,
      mul_assoc]
  | true =>
    obtain ⟨z, hz, hz', c, hc, he⟩ := hD
    have hc' : star c ≠ 1 := by
      intro h
      exact hc (by simpa using congrArg star h)
    apply hc'
    apply hAvoid (put G true z) (put_mem G true K hK z hz) (put_commute G true z hz')
    intro x
    rw [hF, hF, hview, hview, see_put, see_other G (by decide : false ≠ true), one_smul, he,
      star_mul]
    ring

end Chowla.Pair

end

/-! ## Adapted -/

section

open Finset
namespace Chowla.Pair

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module

/-- In the product geometry each basis vector carries the weight of the
corresponding basis vector of its own factor. No basis change is needed. -/
theorem adapted {ι : Type*} [Fintype ι] {L : ι → Type*}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
    (w : ∀ i, Fin (d i) → ℕ)
    (hw : ∀ i j, (D i).filtration.layer j =
      Submodule.span ℚ ((D i).basis '' {k | j ≤ w i k})) :
    ∃ W : Fin (Fintype.card (Σ i, Fin (d i))) → ℕ, ∀ j, (pi D).filtration.layer j =
      Submodule.span ℚ ((pi D).basis '' {k | j ≤ W k}) := by
  classical
  let e := Fintype.equivFin (Σ i, Fin (d i))
  let W := fun k => w (e.symm k).1 (e.symm k).2
  refine ⟨W, fun j => ?_⟩
  ext x
  rw [Basis.mem_span_image]
  change x ∈ (NilpotentLieFiltration.pi (fun i => (D i).filtration)).layer j ↔ _
  rw [NilpotentLieFiltration.mem_pi_layer]
  have re (k) : (pi D).basis.repr x k =
      (D (e.symm k).1).basis.repr (x (e.symm k).1) (e.symm k).2 := by
    change (productFinBasis D).repr x k = _
    rw [productFinBasis, Basis.repr_reindex_apply, Pi.basis_repr]
  constructor
  · intro h k hk
    have hx := h (e.symm k).1
    rw [hw, Basis.mem_span_image] at hx
    apply hx
    exact Finsupp.mem_support_iff.mpr ((re k) ▸ Finsupp.mem_support_iff.mp hk)
  · intro h i
    rw [hw, Basis.mem_span_image]
    intro k hk
    have ht : (pi D).basis.repr x (e ⟨i, k⟩) ≠ 0 := by
      rw [re, e.symm_apply_apply]
      exact Finsupp.mem_support_iff.mp hk
    have ha : j ≤ W (e ⟨i, k⟩) := h (Finsupp.mem_support_iff.mpr ht)
    unfold W at ha
    rw [e.symm_apply_apply] at ha
    exact ha

end Chowla.Pair

end

/-! ## Reduction -/

section

open Finset
namespace Chowla.Pair

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open Levels Direct StepDrop Terminal MarkedGraph Real
open scoped TensorProduct BigOperators ComplexConjugate

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d : ℕ}

/-- The fixed product topology; the rational basis is the product
basis used for Small and Split. -/
def doubled (G : Geometry s d) : Geometry s (Fintype.card (Σ _ : Bool, Fin d)) := by
  let : FiniteDimensional ℚ (Bool → G.L) := (square G).basis.finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (Bool → G.L))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Bool → G.L)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (Bool → G.L)) := by
    let B := (square G).basis.baseChange ℝ
    have hc : Continuous B.equivFun :=
      IsModuleTopology.continuous_of_linearMap B.equivFun.toLinearMap
    exact T2Space.of_injective_continuous B.equivFun.injective hc
  exact { L := Bool → G.L, model := square G }

/-- The part of product formation used here. In particular, the orbit
identity is coefficientwise, and the observable identity holds at all
points of the product space. -/
def Products (s a : ℕ) : Prop :=
  ∀ {d : ℕ} (G : Geometry s d) {r : ℝ} (A D : Nil G), 2 ≤ r →
  A.ComplexityLE r → D.ComplexityLE r → A.normBound ≤ 1 → D.normBound ≤ 1 →
  ∃ (T : Nil (doubled G)) (view : Bool → (square G).Space → G.model.Space),
    T.ComplexityLE ((r + a) ^ a) ∧
    (∀ i z x, view i (z • x) = see G i z • view i x) ∧
    (∀ x, T.observable x = A.observable (view false x) * star (D.observable (view true x))) ∧
    (∀ x, T.eval x = A.eval x * star (D.eval x)) ∧
    (∀ i, VectorPolynomial.map
      ((realificationLieHom (liePiEval (M := fun _ : Bool => G.L) i)).toLinearMap.restrictScalars ℚ)
      T.orbit.log = (if i then D.orbit else A.orbit).log)

/-- In the range of the product theorem, this budget also dominates
both periods and the density loss from the residue-class selection. -/
theorem period_budget {r : ℝ} {a : ℕ} (hr : 2 ≤ r) (ha : 2 ≤ a) :
    4 * r ≤ (r + a) ^ a := by
  have ha' : 2 ≤ (a : ℝ) := by exact_mod_cast ha
  exact (show 4 * r ≤ (r + a) ^ 2 by nlinarith [sq_nonneg r]).trans
    (pow_le_pow_right₀ (by linarith) ha)

/-- Value of the niltest at integer time `n`. -/
def sample {G : Geometry s d} (A : Nil G) (n : ℕ) : ℂ := A.eval (fun _ => n)

theorem sample_bound {G : Geometry s d} (A : Nil G) (hA : A.normBound ≤ 1) (n : ℕ) :
    ‖sample A n‖ ≤ 1 :=
  (A.norm_eval_le _).trans (by exact_mod_cast hA)

theorem sample_progression {G : Geometry s d} (A : Nil G) (b q t : ℕ) :
    (StepDrop.restrict G.model A (↑(q * b)) q).eval (fun _ => t) = sample A (q * (b + t)) := by
  rw [restrict_eval]
  simp [sample, mul_add]

theorem path_aligned {G : Geometry s d} (g : JointPath G) (i : Bool) (A : Nil G)
    (b q : ℕ)
    (he : VectorPolynomial.map
      ((realificationLieHom (liePiEval (M := fun _ : Bool => G.L) i)).toLinearMap.restrictScalars ℚ)
        g.coord.val = (StepDrop.restrict G.model A (↑(q * b)) q).orbit.log) :
    Aligned G g i b q A := by
  unfold Aligned
  rw [he]
  change (pull G.model.filtration.realification (((q * b : ℕ) : ℤ) : ℚ)
    q (traj G.model A)).coord.val = _
  rw [Int.cast_natCast]

/-- The full output before assuming either endpoint has a vertical
character.  We keep the biased progression and the precise test on
which the central-direction criterion was applied. -/
def Factored (G : Geometry s d) (h u v p q : ℕ) (A D : Nil G) (H R : ℝ) : Prop :=
  ∃ b : ℕ, u ≤ q * b ∧ q * b < u + h ∧ v ≤ p * b ∧ p * b < v + h ∧
    ∃ (K : LieSubalgebra ℚ (Bool → G.L)) (T : Nil (doubled G))
      (view : Bool → (square G).Space → G.model.Space),
      Small (square G) K R ∧ Avoids (doubled G).model T K ∧
      Split (square G) (traj (doubled G).model T) K H R ∧
      Aligned G (traj (doubled G).model T) false b q A ∧
      Aligned G (traj (doubled G).model T) true b p D ∧
      (∀ i z x, view i (z • x) = see G i z • view i x) ∧
      (∀ x, T.observable x = A.observable (view false x) * star (D.observable (view true x))) ∧
      ∃ (ρ : ℝ) (m n : ℕ), ρ ≤ R ∧ T.ComplexityLE ρ ∧ 0 < m ∧ (m : ℝ) ≤ exp ρ ∧
        exp (-ρ) * H ≤ n ∧ (n : ℝ) ≤ exp ρ * H ∧ Bias (doubled G).model T 0 m n ρ

theorem Factored.compared {G : Geometry s d} {h u v p q : ℕ} {A D : Nil G} {H R : ℝ}
    (hf : Factored G h u v p q A D H R) (hA : VerticalTest A) (hD : VerticalTest D) :
    Compared G h u v p q A D H R := by
  obtain ⟨b, h₁, h₂, h₃, h₄, K, T, view, hK, hAvoid, hS, hL, hU, hview, hobs, _⟩ := hf
  have hE := central_excludes G hA hD K view hview T.observable hobs hAvoid
  exact ⟨b, h₁, h₂, h₃, h₄, K, _, hK, hE, hS, hL, hU⟩

/-- A large overlap of two native tests gives a controlled factorization of the joint orbit. -/
def Factorization (s C : ℕ) : Prop :=
  ∀ {d h u v N p q : ℕ} {Q r δ : ℝ} {G : Geometry s d} {f g : Word} {A D : Nil G},
    ∀ (w : Fin d → ℕ),
    (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
    Native G h r u f A → Native G h r v g D →
    0 < Q → Q ≤ q → 2 ≤ r → exp (-r) ≤ δ → exp ((r + C) ^ C) ≤ width h Q →
    δ * width h Q ≤ ‖overlap N f g p q‖ →
    Factored G h u v p q A D (width h Q) ((r + C) ^ C)

theorem Factorization.comparison {C : ℕ} (h : Factorization s C) : Comparison s C := by
  intro d h₀ u v N p q Q r δ G f g A D w hw hf hg hA hD hQ hq hr hδ hH he
  exact (h w hw hf hg hQ hq hr hδ hH he).compared hA hD

/-- The one-edge comparison from a product construction and the
univariate central-direction criterion. -/
theorem factor_of_products {a c : ℕ} (ha : 2 ≤ a) (product : Products s a)
    (hc : 2 ≤ c) (h : Criterion.{0} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ Factorization s C := by
  obtain ⟨C, hC, hcost⟩ := StepDrop.compose a c
  refine ⟨C, hC, ?_⟩
  intro d h₀ u v N p q Q r δ G f g A D w hw hf hg hQ hq hr hδ hH he
  let R := (r + a) ^ a
  let H := width h₀ Q
  have hr₀ : 0 ≤ r := by linarith
  have hR : 4 * r ≤ R := period_budget hr ha
  have hR₁ : 1 ≤ R := by linarith
  have hcost' : (R + c) ^ c ≤ (r + C) ^ C := hcost r hr₀
  have hH' : exp ((R + c) ^ c) ≤ H := (exp_le_exp.mpr hcost').trans hH
  have hH₁ : 1 ≤ H := (one_le_exp_iff.mpr (show 0 ≤ (R + c) ^ c from
    (zero_le_one.trans hR₁).trans (StepDrop.growth hc (zero_le_one.trans hR₁)))).trans hH'
  have hH₀ : 0 < H := zero_lt_one.trans_le hH₁
  have hδ₀ : 0 < δ := (exp_pos _).trans_le hδ
  obtain ⟨b, m, n, h₁, h₂, h₃, h₄, hm, hm', hn, hn', hs⟩ :=
    cofactor (A := sample A) (D := sample D) (r := r) (u := u) (v := v)
      hf.data hg.data hQ hq hH₁ (mul_pos hδ₀ hH₀) he
  have hb (i : ℕ) : ‖pair (sample A) (sample D) p q (b + m * i)‖ ≤ 1 := by
    rw [pair, norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sample_bound A hf.norm _)).trans
      (sample_bound D hg.norm _)
  obtain ⟨hmR, hnL, hnR, hbias⟩ := density (by linarith : 1 ≤ r) hR hδ hH₀ hm' hn hn' hb hs
  let A' := StepDrop.restrict G.model A (↑(q * b)) q
  let D' := StepDrop.restrict G.model D (↑(p * b)) p
  obtain ⟨T, view, hT, hview, hobs, hev, horb⟩ := product G A' D' hr
    hf.complexity hg.complexity hf.norm hg.norm
  have hB : Bias (doubled G).model T 0 m n R := by
    have heq (i : ℕ) : T.eval (fun _ => (0 : ℤ) + m * i) =
        pair (sample A) (sample D) p q (b + m * i) := by
      rw [hev, zero_add, ← Nat.cast_mul]
      unfold A' D'
      rw [sample_progression, sample_progression]
      rfl
    unfold Bias
    simp_rw [heq]
    exact hbias
  obtain ⟨W, hW⟩ := adapted (fun _ : Bool => G.model) (fun _ => w) (fun _ => hw)
  obtain ⟨K, hK, hAvoid, hS⟩ := h (doubled G).model W hW T 0 m n R H hR₁ hT hH'
    (by simpa using (mul_pos (exp_pos R) hH₀).le) hm hmR hnL hnR hB
  let y := traj (doubled G).model T
  have hL : Aligned G y false b q A := path_aligned (G:=G) y false A b q (horb false)
  have hU : Aligned G y true b p D := path_aligned (G:=G) y true D b p (horb true)
  exact ⟨b, h₁, h₂, h₃, h₄, K, T, view, hK.mono _ hcost', hAvoid, hS.mono _ hH₀ hcost', hL, hU,
    hview, hobs, R, m, n, (StepDrop.growth hc (zero_le_one.trans hR₁)).trans hcost',
    hT, hm, hmR, hnL, hnR, hB⟩

theorem of_products {a c : ℕ} (ha : 2 ≤ a) (product : Products s a)
    (hc : 2 ≤ c) (h : Criterion.{0} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ Comparison s C := by
  obtain ⟨C, hC, hr⟩ := factor_of_products ha product hc h
  exact ⟨C, hC, hr.comparison⟩

end Chowla.Pair

end

open Finset
namespace Chowla.Pair

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open Levels Direct StepDrop Terminal MarkedGraph Real
open scoped TensorProduct BigOperators ComplexConjugate

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

/-- The conjugated product construction has all the quantitative and
equivariance properties required by the comparison. -/
theorem products (s : ℕ) : ∃ a : ℕ, 2 ≤ a ∧ Products s a := by
  obtain ⟨a, ha, hcost⟩ := exists_productNiltestBudget_bound
  refine ⟨a, ha, ?_⟩
  intro d G r A D hr hA hD hA' hD'
  obtain ⟨T, hT, _, horb, hev, hobs⟩ := Joint.exists_cross G hr A D hA hD hA' hD'
  refine ⟨T, Joint.view (fun _ : Bool => G), hT.mono (hcost r (by linarith)), ?_, hobs, hev, ?_⟩
  · exact productProjection_smul (fun _ : Bool => G.model)
  · intro i
    rw [horb]
    exact NilpotentLieFiltration.piRealOrbit_project_log (fun _ : Bool => G.model.filtration)
      (fun j => if j then D.orbit else A.orbit) i

/-- Full smallness, avoidance and splitting before using verticality. -/
theorem factorization {s c : ℕ} (hc : 2 ≤ c) (h : Criterion.{0} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ Factorization s C := by
  obtain ⟨a, ha, hprod⟩ := products s
  exact factor_of_products ha hprod hc h

/-- Nonabelian comparison on one edge with prescribed subgroup criterion. -/
theorem comparison {s c : ℕ} (hc : 2 ≤ c) (h : Criterion.{0} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ Comparison s C := by
  obtain ⟨a, ha, hprod⟩ := products s
  exact of_products ha hprod hc h

end Chowla.Pair

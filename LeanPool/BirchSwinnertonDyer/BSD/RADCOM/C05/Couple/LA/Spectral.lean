/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Couple.Response
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Region.Theory
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.DetBlock
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Couple.LA.Density
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Diag
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Couple.SlotBasic
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.PairsBasic
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.QMat.Cast
import Mathlib.Analysis.Matrix.Spectrum
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Region.Proof

/-!
# Density of paired diagonal tests in all active widths

Finite real linear algebra and approximation. If A,B are positive definite
real symmetric widths, write A=XX*, B=(X⁻¹)*diag(t)X⁻¹. Then approximate X
and t by rationals.

Also the atomic determinant computation. Together with `Density` this proves
the volume extension task.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Couple

open Filter Topology

namespace Density

variable {ι : Type} [Fintype ι] {A B : HMat ι}

omit [Fintype ι] in
open scoped Classical in
theorem spectral [Finite ι] (ha : A.PosDef) (har : A.EntriesIn qReal) :
    ∃ (U : QMat ι ι) (t : ι → ℝ), U.EntriesIn qReal ∧
      U * U.adj = 1 ∧ IsUnit U ∧
      (∀ i, 0 < t i) ∧ A.pull U = HMat.diag t := by
  cases nonempty_fintype ι
  obtain ⟨M, hM⟩ := (QMat.exists_ofReal_iff _).mpr har
  have h : M.IsHermitian := by
    apply QMat.ofReal_injective
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← QMat.adj_ofReal, hM,
      HMat.adj_mat]
  let V : Matrix ι ι ℝ := h.eigenvectorUnitary
  let U := QMat.ofReal V
  have hvadj : QMat.ofReal (star V) = U.adj := by simp [U, Matrix.star_eq_conjTranspose]
  have hu : U * U.adj = 1 := by
    rw [← hvadj, show U = QMat.ofReal V from rfl, ← QMat.ofReal_mul]
    simp [V]
  have hi := QMat.isUnit_of_mul_eq_one hu
  have he := h.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at he
  change star V * M * V = Matrix.diagonal h.eigenvalues at he
  have he' : A.pull U = HMat.diag h.eigenvalues := by
    apply HMat.ext
    rw [HMat.mat_pull, ← hvadj, ← hM, show U = QMat.ofReal V from rfl,
      ← QMat.ofReal_mul, ← QMat.ofReal_mul, he]
    ext i j : 1
    by_cases hij : i = j <;> simp [QMat.diag_apply, hij]
  refine ⟨U, _, QMat.entriesIn_ofReal _, hu, hi, HMat.posDef_diag.mp ?_, he'⟩
  rw [← he']
  exact ha.pull (QMat.isUnit_iff_isFullCol.mp hi)

omit [Fintype ι] in
open scoped Classical in
theorem factor [Finite ι] (ha : A.PosDef) (har : A.EntriesIn qReal) :
    ∃ Y : QMat ι ι, Y.EntriesIn qReal ∧ IsUnit Y ∧ Y.cov = A := by
  cases nonempty_fintype ι
  obtain ⟨U, t, hr, hu, hi, ht, he⟩ := spectral ha har
  let D := HMat.diag fun i => Real.sqrt (t i)
  have hd : D.EntriesIn qReal :=
    HMat.entriesIn_diag.mpr fun _ => coe_mem_qReal _
  have hdp : D.PosDef := HMat.posDef_diag.mpr fun _ => Real.sqrt_pos.mpr (ht _)
  have hsq : D.mat.cov = HMat.diag t := by
    apply HMat.ext
    rw [HMat.mat_cov, HMat.adj_mat]
    simp only [D, HMat.mat_diag, QMat.diag_mul_diag]
    congr 1
    funext i
    rw [← Quaternion.coe_mul, Real.mul_self_sqrt (ht i).le]
  refine ⟨U * D.mat, hr.mul hd, hi.mul hdp.isUnit, ?_⟩
  rw [QMat.cov_mul, hsq, ← he, ← HMat.pull_adj, ← HMat.pull_mul, hu, HMat.pull_one]

omit [Fintype ι] in
open scoped Classical in
theorem spectral_pair [Finite ι] (ha : A.PosDef) (har : A.EntriesIn qReal)
    (hb : B.PosDef) (hbr : B.EntriesIn qReal) :
    ∃ (X : QMat ι ι) (t : ι → ℝ), X.EntriesIn qReal ∧ IsUnit X ∧ (∀ i, 0 < t i) ∧
      X.cov = A ∧ (HMat.diag t).pull X⁻¹ = B := by
  cases nonempty_fintype ι
  obtain ⟨Y, hyr, hy, hya⟩ := factor ha har
  obtain ⟨U, t, hr, hu, hi, ht, he⟩ :=
    spectral (hb.pull (QMat.isUnit_iff_isFullCol.mp hy)) (hbr.pull hyr)
  refine ⟨Y * U, t, hyr.mul hr, hy.mul hi, ht, ?_, ?_⟩
  · have : U.cov = 1 := HMat.ext hu
    rw [QMat.cov_mul, this, HMat.one_push, hya]
  · rw [← he, ← HMat.pull_mul, ← HMat.pull_mul, ← QMat.mul_assoc,
      QMat.mul_inv (hy.mul hi), HMat.pull_one]

open scoped Classical in
theorem approx (x : ℝ) : ∃ f : ℕ → ℚ, Tendsto (fun n => (f n : ℝ)) atTop (𝓝 x) := by
  obtain ⟨g, hr, hg⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast x)
  choose f hf using hr
  exact ⟨f, (funext hf).symm ▸ hg⟩

omit [Fintype ι] in
open scoped Classical in
theorem approx_matrix [Finite ι] {X : QMat ι ι} (hr : X.EntriesIn qReal) :
    ∃ f : ℕ → QMat ι ι, (∀ n, (f n).EntriesIn qRat) ∧ Tendsto f atTop (𝓝 X) := by
  cases nonempty_fintype ι
  obtain ⟨M, rfl⟩ := (QMat.exists_ofReal_iff _).mpr hr
  choose g hg using fun i j => approx (M i j)
  refine ⟨fun n => QMat.ofRat (Matrix.of fun i j => g i j n),
    fun _ => QMat.entriesIn_ofRat _, QMat.tendsto_iff_apply.mpr fun i j => ?_⟩
  simpa [Function.comp_def, qcoe_ratCast] using
    (Quaternion.continuous_coe.tendsto _).comp (hg i j)

omit [Fintype ι] in
open scoped Classical in
theorem closure_pairs [Finite ι] (ha : A.PosDef) (har : A.EntriesIn qReal)
    (hb : B.PosDef) (hbr : B.EntriesIn qReal) :
    (A, B) ∈ closure {w | ∃ (X : QMat ι ι) (t : ι → ℚ),
      X.EntriesIn qRat ∧ IsUnit X ∧ (∀ i, 0 < t i) ∧
      w = (X.cov, (HMat.diag fun i => t i).pull X⁻¹)} := by
  cases nonempty_fintype ι
  obtain ⟨X, t, hr, hu, ht, rfl, rfl⟩ := spectral_pair ha har hb hbr
  obtain ⟨f, hfr, hf⟩ := approx_matrix hr
  choose g hg using fun i => approx (t i)
  have hdiag : Tendsto (fun n => HMat.diag fun i => (g i n : ℝ))
      atTop (𝓝 (HMat.diag t)) :=
    (HMat.continuous_diag.tendsto _).comp (tendsto_pi_nhds.mpr hg)
  have hlim := ((QMat.continuous_cov.tendsto _).comp hf).prodMk_nhds
    ((HMat.continuous_pull.tendsto _).comp (hdiag.prodMk_nhds
      ((QMat.continuousAt_inv hu).tendsto.comp hf)))
  apply mem_closure_of_tendsto hlim
  have hg' : ∀ᶠ n in atTop, ∀ i, 0 < g i n := eventually_all.mpr fun i => by
    filter_upwards [(hg i).eventually (lt_mem_nhds (ht i))] with n hn
    exact_mod_cast hn
  filter_upwards [hg', hf.eventually (Units.isOpen.mem_nhds hu)] with n ht hu
  exact ⟨_, _, hfr n, hu, ht, rfl⟩

end Density

namespace Density

variable {k : Kinds} {p : Pairs} {pool : Set ℕ}

open scoped Classical in
/-- Atom diagonal test. -/
def Test (b : ℕ) (L : Slot k) : Prop :=
  ∃ (a : Fin b → AtomPair k) (t : Fin b → ℚ), (∀ i, 0 < t i) ∧ L = ∑ i, (a i).slot (t i)

open scoped Classical in
theorem exists_leg (hp : p.Valid k pool) (b : ℕ) (c : Bool) (s : Shape k)
    (h : (k.coord (p.axes b)).Same s) :
    ∃ A : HMat (Fin b), A.PosDef ∧ A.EntriesIn qReal ∧
      A.pull (p.proj c b) = (s.part c).I := by
  let M := p.proj c b
  let t := s.part c
  have ht : (k.coord (p.axisSet c b)).Same t := by
    simpa [Kinds.part_coord, hp.part_axes] using h.part c
  refine ⟨t.I.pull M.adj, ?_, (t.valid_self false).real_entries.pull (p.entries_proj c b qReal).adj,
    ?_⟩
  · obtain ⟨e, he, he'⟩ := ht.strict
    have hMM : M.sq = (k.coord (p.axisSet c b)).I :=
      HMat.ext (hp.adj_mul_proj c b)
    rw [← hMM] at he'
    have hle := HMat.pull_mono M.adj he'
    dsimp only at hle
    rw [HMat.smul_pull, ← QMat.sq_mul, hp.proj_mul_adj] at hle
    have h1 : (1 : QMat (Fin b) (Fin b)).sq = 1 := HMat.ext (by simp)
    rw [h1] at hle
    exact (HMat.posDef_one.smul he).of_le hle
  · rw [← HMat.pull_mul, hp.adj_mul_proj]
    change _ = t.I
    have ht' : t.I.mat.RowLE (QMat.diagId (p.axisSet c b)) := ht.symm.fits
    simpa using HMat.pull_rowProj_eq_self.mpr ht'

variable {ι : Type} [Fintype ι]

open scoped Classical in
theorem diag_unit (d : ι → ℝ) :
    HMat.diag d = ∑ i, d i • (QMat.unitRow i).sq := by
  rw [HMat.diag_eq_sum]
  simp_rw [← QMat.adj_unitCol, QMat.sq_adj]

open scoped Classical in
theorem diag_pull (d : ι → ℝ) (M : QMat ι ℕ) :
    (HMat.diag d).pull M = ∑ i, d i • (QMat.unitRow i * M).sq := by
  rw [diag_unit, HMat.sum_pull]
  simp_rw [HMat.smul_pull, QMat.sq_mul]

open scoped Classical in
public theorem cross (M N : QMat ι ℕ) :
    ∑ i : ι, (QMat.unitRow i * M).adj * (QMat.unitRow i * N) = M.adj * N := by
  have h := diag_unit (1 : ι → ℝ)
  simp only [HMat.diag_one, Pi.one_apply, one_smul] at h
  calc
    _ = M.adj * ((∑ i : ι, (QMat.unitRow i).sq).mat * N) := by
      rw [HMat.mat_sum, QMat.sum_mul, QMat.mul_sum]
      simp only [QMat.adj_mul, HMat.mat_sq, QMat.mul_assoc]
    _ = _ := by rw [← h, HMat.mat_one, QMat.one_mul]

end Density

namespace Density

variable {k : Kinds}

open scoped Classical in
/-- Atomic determinant calculation, also used for `AtomAPI.area` at c=0. -/
public theorem atom_delta (a : AtomPair k) (ha : (a.width 1).mat.rank = 2)
    (t : ℚ) (c : ℝ) :
    (a.width 1).relDelta (a.width t + c • a.pair) = max ((t : ℝ) - c^2) 0 := by
  let X := QMat.vcat a.x a.y
  let I : HMat (Unit ⊕ Unit) := 1
  have he : I.pull X = a.width 1 := by
    apply HMat.ext
    simp [I, X, QMat.hcat_mul_vcat, AtomPair.width]
  let B : HMat Unit := 1
  let W := B.aug (c • 1) t
  have hw : W.pull X = a.width t + c • a.pair := by
    apply HMat.ext
    rw [AtomPair.width, ← Rat.cast_smul_eq_qsmul ℝ, HMat.mat_pull, QMat.mul_assoc]
    simp [W, X, B, HMat.aug, HMat.scalar_eq_smul,
      QMat.hcat_mul_vcat, QMat.block, QMat.vcat_mul, AtomPair.mat_pair,
      QMat.mul_add, QMat.smul_mul, QMat.mul_smul]
    abel
  have hi : I.IsCost 0 := HMat.isCost_zero zero_le_one
  have hi' : (I.pull X).mat.rank = I.mat.rank := by rw [he, ha]; simp [I]
  have eq := hi.capacity_pull (W := W) (QMat.rowLE_one _) hi'
  rw [HMat.zero_pull, HMat.capacity_zero_cost, HMat.capacity_zero_cost,
    he, hw] at eq
  rw [eq, HMat.relDelta_one, HMat.detP_aug]
  have hb : B⁻¹ = 1 := HMat.ext QMat.inv_one
  rw [hb]
  simp [B, HMat.one_quad, QMat.norm_one]

end Density

open Density

end OAI.NumberTheory.BSD.RADCOM.C05.Couple

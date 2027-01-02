/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Index

/-!
# Persistence of the signed lower bound near an isolated intersection
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division

open unitInterval Real
variable {P : Type} {n : ℕ} {f g : Form}

theorem finite_stays (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hi : NoRealInfinity f g) : stays f g := by
  intro v hv h₁ h₂ h₃
  let a := coords.symm v
  have ha : a ≠ 0 := by simpa [a] using hv
  let z : Sphere := ⟨‖a‖⁻¹ • a, by
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]⟩
  have he : coords z.val = ‖a‖⁻¹ • v := by
    change coords (‖a‖⁻¹ • a) = _
    simp [a]
  have h : value f z = 0 ∧ value g z = 0 := by
    change eval (coords z.val) f = 0 ∧ eval (coords z.val) g = 0
    rw [he, hf.eval_smul, hg.eval_smul, h₁, h₂, mul_zero]
    exact ⟨rfl, rfl⟩
  apply hi ⟨z, h⟩
  change coords z.val 2 = 0
  simp [he, h₃]

variable (D : Chart P n f g)

/-- The point is within `ε` of center `j`, inside its disk and strictly outside the other disks. -/
def inDisk (ε : ℝ) (q : Point) (j : P) :=
  dist q (D.center j) < ε ∧ distanceSq (D.center j) q < D.radius j ^ 2 ∧
  ∀ k, k ≠ j → D.radius k ^ 2 < distanceSq (D.center k) q

theorem near_disk [Finite P] (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hi : NoRealInfinity f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q, zeroAt (deform n 0 f t) (deform n 1 g t) q →
      ∃ j, inDisk D ε q j := by
  have hs : stays (deform n 0 f 0) (deform n 1 g 0) := by
    rw [deform_zero, deform_zero]; exact finite_stays hf hg hi
  suffices hh : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q : Unit → Point,
      (∀ i, zeroAt (deform n 0 f t) (deform n 1 g t) (q i)) →
      ∃ j, inDisk D ε (q ()) j from
    hh.mono fun _ h q hq => h (fun _ => q) (fun _ => hq)
  apply no_escape (deform n 0 f) (deform n 1 g)
    (deformation_degree hf (dir_degree n 0)) (deformation_degree hg (dir_degree n 1))
    (deform_cont _ _ _) (deform_cont _ _ _) hs (fun _ q => ∃ j, inDisk D ε (q ()) j)
  intro q hq
  rw [deform_zero, deform_zero] at hq
  obtain ⟨i, hi⟩ := (D.roots _).mp (hq ())
  have cc (j : P) : Continuous (fun p => distanceSq (D.center j) p) := by
    unfold distanceSq; fun_prop
  have hh : ∀ᶠ p in 𝓝 (D.center i), inDisk D ε p i := by
    apply Eventually.and (Metric.ball_mem_nhds _ hε)
    apply Eventually.and ((cc i).continuousAt.eventually (eventually_lt_nhds
      (show distanceSq (D.center i) (D.center i) < D.radius i ^ 2 by
        simpa [distanceSq] using sq_pos_of_pos (D.positive i))))
    apply eventually_all.mpr
    intro k
    by_cases hk : k = i
    · simp [hk]
    exact ((cc k).continuousAt.eventually (eventually_gt_nhds
      (show D.radius k ^ 2 < distanceSq (D.center k) (D.center i) from
        D.separated k i hk))).mono fun _ he _ => he
  rw [← hi] at hh
  have ct : Continuous (fun p : ℝ × (Unit → Point) => p.2 ()) := by fun_prop
  exact (ct.continuousAt.eventually hh).mono fun _ h => ⟨i, h⟩

theorem fixed_winds (j : P) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ d, Winds (D.boundary j).path d ↔
      Winds (fun u => pairAt (deform n 0 f t) (deform n 1 g t)
        (around (D.center j) (D.radius j) u)) d := by
  let q := around (D.center j) (D.radius j)
  let F (t : ℝ) (u : I) := pairAt (deform n 0 f t) (deform n 1 g t) (q u)
  have hc : Continuous (Function.uncurry F) := by
    have cq : Continuous (fun w : ℝ × I => (w.1, affine (q w.2))) := by
      apply Continuous.prodMk continuous_fst
      apply continuous_pi
      intro i
      fin_cases i <;> dsimp [affine, q, around] <;> fun_prop
    have u := (deform_cont n 0 f).comp cq
    have v := (deform_cont n 1 g).comp cq
    refine ((Complex.continuous_ofReal.comp u).add
      ((Complex.continuous_ofReal.comp v).mul (continuous_const (y := Complex.I)))).congr ?_
    exact fun w => Complex.re_add_im (F w.1 w.2)
  have hl (t) : F t 1 = F t 0 := by unfold F q; rw [around_closed]
  have he : F 0 = (D.boundary j).path := by unfold F; rw [deform_zero, deform_zero]; rfl
  have hh := winds_near F 0 hc hl (by rw [he]; exact (D.boundary j).avoids)
  rw [he] at hh
  exact hh

variable [Fintype P] [DecidableEq P]

omit [Fintype P] in
/-- Every small disk inherits precisely the signed sum of the nearby simple roots. -/
theorem nearby [Finite P] (hn : 0 < n) (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hi : NoRealInfinity f g) : Nearby D (dir n 0) (dir n 1) := by
  let := Fintype.ofFinite P
  intro ε hε
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < ε :=
    (continuous_abs.continuousAt.eventually (eventually_lt_nhds (by simpa using hε)))
  have hw := eventually_all.mpr (fixed_winds D)
  obtain ⟨t, ⟨S, hs⟩, ht, hq, hb⟩ := ((generic_simple hn hf hg).and
    ((he.and ((near_disk D hf hg hi hε).and hw)).filter_mono nhdsWithin_le_nhds)).exists
  choose parent hp using fun i => hq (S.real i) ⟨(S.at_real i).1, (S.at_real i).2.1⟩
  refine ⟨t, ht, S, parent, fun i => (hp i).1, fun j => ?_⟩
  apply Winds.eq_degree
  apply (hb j _).mpr
  apply signed_disk (deformation_degree hf (dir_degree n 0) t)
    (deformation_degree hg (dir_degree n 1) t) S _ (D.positive j)
  · intro i hi
    rw [← (mem_filter.mp hi).2]
    exact (hp i).2.1
  · intro q hq h₁ h₂
    obtain ⟨i, rfl⟩ := hs q h₁ h₂
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, Classical.byContradiction fun h =>
      (not_lt.mpr hq) ((hp i).2.2 _ (Ne.symm h))⟩, rfl⟩

omit [DecidableEq P] in
theorem signed_lower (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    (hi : NoRealInfinity f g) : (n : ℤ) ≤ count D.moment D.degree := by
  classical
  exact (nearby D hn hf.1 hg.1 hi).lower hn hf hg hi (dir_degree n 0) (dir_degree n 1)

end ForgetDB.Harmonics.Signed.Gichev

/-
Copyright (c) 2026 Pedro Tradacete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pedro Tradacete
-/
module

public import LeanPool.PositiveInvariantSubspace.Limit

/-!
# Word inclusions and cyclicity

The averaging proof in §4 uses the binary fibre and splitting arguments also used by
Claude (Anthropic) in §5 of the earlier ℓ² counterexample. This proof applies them to the
positive matrix tower realized by the Lebesgue refinements.

[Earlier ℓ² proof, §5](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.pdf)
-/

@[expose] public section

noncomputable section
open Polynomial Filter
open scoped Topology

namespace PositiveInvariantSubspace

/-- §4. Words of length k in the two copies. -/
abbrev Word (k : ℕ) := Fin k → Bool

/-- §4. The k-fold inclusion and the coordinate inclusion Jₛ for a single word. -/
def iterInclusion (n : ℕ) : (k : ℕ) → Level n →L[ℂ] Level (n + k)
  | 0 => ContinuousLinearMap.id ℂ _
  | k + 1 => (inclusion (n + k)).comp (iterInclusion n k)

/-- The isometric embedding obtained by following the specified sequence of copies. -/
def wordMap (n : ℕ) : (k : ℕ) → Word k → (Level n →L[ℂ] Level (n + k))
  | 0, _ => ContinuousLinearMap.id ℂ _
  | k + 1, s => ((standardCopies (dim (n + k))).J (s (Fin.last k))).comp
      (wordMap n k (fun i => s i.castSucc))

/-- §4. The factor 2 to the power k/2. -/
def wordScale (k : ℕ) := Real.sqrt 2 ^ k

private def appendWord (k : ℕ) : Bool × Word k ≃ Word (k + 1) where
  toFun p := Fin.lastCases p.1 p.2
  invFun s := (s (Fin.last k), fun i => s i.castSucc)
  left_inv := by intro p; simp
  right_inv := by intro s; funext i; exact Fin.lastCases (by simp) (by simp) i

private theorem copies_pull_push {d D : ℕ} (c : Copies d D) (s t : Bool) (x : K d) :
    (c.J s).adjoint (c.J t x) = if s = t then x else 0 := by
  have h := DFunLike.congr_fun (copies_cross c s t) x
  split_ifs at * <;> exact h

private theorem word_pull_push (n k : ℕ) (s t : Word k) (v : Level n) :
    (wordMap n k s).adjoint (wordMap n k t v) = if s = t then v else 0 := by
  classical
  induction k with
  | zero => simp [wordMap, ContinuousLinearMap.adjoint_id, Subsingleton.elim s t]
  | succ k ih =>
    let s' : Word k := fun i => s i.castSucc
    let t' : Word k := fun i => t i.castSucc
    have eq_words : s = t ↔ s (Fin.last k) = t (Fin.last k) ∧ s' = t' := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h, h'⟩; funext i; exact Fin.lastCases h (congrFun h') i
    rw [wordMap, wordMap]
    erw [ContinuousLinearMap.adjoint_comp ((standardCopies _).J (s (Fin.last k))) (wordMap n k s')]
    change (wordMap n k s').adjoint (((standardCopies _).J (s (Fin.last k))).adjoint
      ((standardCopies _).J (t (Fin.last k)) (wordMap n k t' v))) = _
    rw [copies_pull_push]
    simp only [eq_words]
    split_ifs <;> simp_all

private theorem iterInclusion_sum (n k : ℕ) :
    iterInclusion n k = (wordScale k)⁻¹ • ∑ s : Word k, wordMap n k s := by
  classical
  induction k with
  | zero => simp [iterInclusion, wordMap, wordScale, Finset.univ_unique]
  | succ k ih =>
    rw [← (appendWord k).sum_comp (wordMap n (k + 1)), Fintype.sum_prod_type, Fintype.sum_bool]
    apply DFunLike.ext; intro x
    change inclusion (n + k) (iterInclusion n k x) = _
    simp only [ih, inclusion, smul_apply, add_apply, sum_apply, appendWord, Equiv.coe_fn_mk,
      wordMap, Fin.lastCases_last, Fin.lastCases_castSucc, wordScale, pow_succ, mul_inv_rev,
        smul_add]
    let c := standardCopies (dim (n + k))
    let z := ∑ t : Word k, wordMap n k t x
    have group (u : Bool) : (∑ t : Word k, (c.J u).comp (wordMap n k t)) x = c.J u z := by
      simp only [sum_apply, z, map_sum, ContinuousLinearMap.comp_apply]
    change (Real.sqrt 2)⁻¹ • (c.J false ((Real.sqrt 2 ^ k)⁻¹ • z)) +
      (Real.sqrt 2)⁻¹ • (c.J true ((Real.sqrt 2 ^ k)⁻¹ • z)) = _
    erw [group true, group false]
    simp only [ContinuousLinearMap.map_smul_of_tower, smul_smul]
    exact add_comm _ _

/-- §4. Mutually orthogonal isometric copies and the normalized sum formula for the inclusion. -/
theorem word_geometry (n k : ℕ) :
    (∀ s : Word k, Isometry (wordMap n k s)) ∧
    (∀ s t : Word k, s ≠ t → (wordMap n k s).adjoint.comp (wordMap n k t) = 0) ∧
    iterInclusion n k = (wordScale k)⁻¹ • ∑ s : Word k, wordMap n k s ∧
    (∀ (s : Word k) (v : Level n), wordScale k • (wordMap n k s).adjoint (iterInclusion n k v)
      = v) ∧
    (realize (n + k)).comp (iterInclusion n k) = realize n := by
  classical
  have iso (s : Word k) : Isometry (wordMap n k s) := by
    apply (wordMap n k s).isometry_iff_adjoint_comp_self.mpr
    apply DFunLike.ext; intro x; simpa using word_pull_push n k s s x
  refine ⟨iso, ?_, iterInclusion_sum n k, ?_, ?_⟩
  · intro s t hst
    apply DFunLike.ext; intro x
    simpa [hst] using word_pull_push n k s t x
  · intro s v
    rw [iterInclusion_sum]
    simp only [smul_apply, sum_apply, ContinuousLinearMap.map_smul_of_tower, map_sum,
      word_pull_push, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_smul]
    have hpos : 0 < wordScale k := by unfold wordScale; positivity
    simp [hpos.ne']
  · clear iso
    induction k with
    | zero => rfl
    | succ k ih =>
      change (realize (n + k + 1)).comp ((inclusion (n + k)).comp (iterInclusion n k)) = _
      rw [← ContinuousLinearMap.comp_assoc, (realize_spec (n + k)).2.2.2]
      exact ih

/-- §4. The block sum for independently prescribed operators on all descendants. -/
def wordSum (n k : ℕ) (A : Word k → LevelOp n) : LevelOp (n + k) :=
  ∑ s, corner (wordMap n k s) (A s)



private theorem corner_comp {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (J : F →L[ℂ] G) (L : E →L[ℂ] F) (A : Op ℂ E) :
    corner (J.comp L) A = corner J (corner L A) := by
  unfold corner
  rw [ContinuousLinearMap.adjoint_comp]
  rfl

private theorem corner_sum {E F ι : Type*} [Fintype ι] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (J : E →L[ℂ] F) (A : ι → Op ℂ E) : corner J (∑ i, A i) = ∑ i, corner J (A i) := by
  ext x
  simp [corner, sum_apply, map_sum]

/-- Lemma 4.1, proof. Grouping by the last sign gives a two-copy block sum. -/
theorem wordSum_succ (n k : ℕ) (B : Word (k + 1) → LevelOp n) :
    wordSum n (k + 1) B = (standardCopies (dim (n + k))).dualBlock
      (wordSum n k fun s => B (Fin.lastCases false s))
      (wordSum n k fun s => B (Fin.lastCases true s)) := by
  classical
  unfold wordSum Copies.dualBlock
  rw [← (appendWord k).sum_comp (fun s => corner (wordMap n (k + 1) s) (B s)),
    Fintype.sum_prod_type, Fintype.sum_bool]
  apply (add_comm _ _).trans
  congr 1 <;> rw [corner_sum] <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    simp only [appendWord, Equiv.coe_fn_mk, wordMap, Fin.lastCases_last, Fin.lastCases_castSucc] <;>
    exact corner_comp _ _ _

/-- Lemma 4.1. The error accumulates from n+1 through n+k, including zero error for k = 0. -/
theorem word_sum_approximation {a : Stages} (ha : Admissible a) (n k : ℕ) (hn : 1 ≤ n)
    (B : Word k → LevelOp n) (hB : ∀ s, B s ∈ idealBall (a.t n)) :
    ∃ A ∈ idealBall (a.t (n + k)),
      ‖A - wordSum n k B‖ ≤ ∑ j ∈ Finset.range k, budget a.μ (n + 1 + j) := by
  classical
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  subst n
  set n := m + 1
  induction k with
  | zero =>
    let s : Word 0 := default
    refine ⟨B s, hB s, ?_⟩
    have hword : wordSum n 0 B = B s := by
      have same (t : Word 0) : t = s := Subsingleton.elim _ _
      simp [wordSum, wordMap, corner, Finset.univ_unique, ContinuousLinearMap.adjoint_id, same]
    simp only [Nat.succ_eq_add_one, Nat.add_zero, Finset.range_zero, Finset.sum_empty,
      norm_le_zero_iff]
    exact sub_eq_zero.mpr hword.symm
  | succ k ih =>
    let B₀ (s : Word k) := B (Fin.lastCases false s)
    let B₁ (s : Word k) := B (Fin.lastCases true s)
    obtain ⟨A₀, h₀, e₀⟩ := ih B₀ (fun s => hB _)
    obtain ⟨A₁, h₁, e₁⟩ := ih B₁ (fun s => hB _)
    let c := standardCopies (dim (n + k))
    obtain ⟨G, hG, eG⟩ := (ha.step (n + k)).lift A₀ h₀ A₁ h₁
    refine ⟨G, hG, ?_⟩
    rw [wordSum_succ, Finset.sum_range_succ]
    have sub_blocks : c.dualBlock A₀ A₁ - c.dualBlock (wordSum n k B₀) (wordSum n k B₁) =
        c.dualBlock (A₀ - wordSum n k B₀) (A₁ - wordSum n k B₁) := by
      ext x; simp [Copies.dualBlock, corner]; abel
    have eC := (dist_triangle G (c.dualBlock A₀ A₁) (c.dualBlock (wordSum n k B₀) (wordSum n k B₁)))
    simp only [dist_eq_norm] at eC
    rw [sub_blocks, dualBlock_norm] at eC
    have hi : n + 1 + k = n + k + 1 := by omega
    rw [hi]
    exact eC.trans ((add_le_add eG (max_le e₀ e₁)).trans_eq (add_comm _ _))

/-- §4. Coordinates of an orthogonal projection in its own level. -/
def levelCoordinates (n : ℕ) (f : H) : Level n := (realize n).adjoint f

/-- §4. The vectors vₛ and wₛ, expressed in Kₙ. -/
def wordVector (n k : ℕ) (f : H) (s : Word k) : Level n :=
  wordScale k • (wordMap n k s).adjoint (levelCoordinates (n + k) f)

/-- §4. A base level approximating both unit vectors. Index b is n−1 in the paper. -/
def BaseClose (b : ℕ) (f g : H) : Prop :=
  ‖f - projection b f‖ ≤ 1 / 16 ∧ ‖g - projection b g‖ ≤ 1 / 16

/-- §4. Strong convergence supplies one base level for both vectors. -/
theorem exists_close_base (f g : H) : ∃ b, BaseClose b f g := by
  have close (x : H) : ∀ᶠ n in atTop, ‖x - projection n x‖ < 1 / 16 := by
    simpa [dist_eq_norm, norm_sub_rev] using
      (Metric.tendsto_nhds.mp ((projection_spec 0).2.2.2.2.2 x) (1 / 16) (by norm_num))
  exact ((close f).and (close g)).exists.imp fun _ h => ⟨h.1.le, h.2.le⟩

/-- §4. Error from the common ancestor in the (b+1)-st level. -/
def wordError (b k : ℕ) (f : H) (s : Word k) : ℝ :=
  ‖wordVector (b + 1) k f s - inclusion b (levelCoordinates b f)‖

/-- §4. The words for which both errors are small. -/
def goodWords (b k : ℕ) (f g : H) : Finset (Word k) :=
  Finset.univ.filter fun s => wordError b k f s ≤ 1 / 4 ∧ wordError b k g s ≤ 1 / 4

private theorem dyadic_mul_wordScale_sq (k : ℕ) : dyadic k * wordScale k ^ 2 = 1 := by
  unfold dyadic wordScale
  rw [← pow_mul, Nat.mul_comm k 2, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← mul_pow]
  norm_num

/-- §4. The normalized mean-square error is exactly the sum of squared descendant projections. -/
theorem word_mean_square (b k : ℕ) (f : H) :
    dyadic k * (∑ s : Word k, (wordError b k f s) ^ 2) =
      ∑ s : Word k, ‖(wordMap (b + 1) k s).adjoint
        (levelCoordinates (b + 1 + k) f - iterInclusion (b + 1)
          k (inclusion b (levelCoordinates b f)))‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  let u := inclusion b (levelCoordinates b f)
  let J := wordMap (b + 1) k s
  have h := (word_geometry (b + 1) k).2.2.2.1 s u
  change dyadic k * ‖wordScale k • J.adjoint (levelCoordinates (b + 1 + k) f) - u‖ ^ 2 = _
  conv_lhs => rhs; lhs; arg 1; rhs; rw [← h]
  rw [← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg (by
      unfold wordScale
      positivity), mul_pow,
    ← mul_assoc, dyadic_mul_wordScale_sq, one_mul]


private theorem word_bessel (n k : ℕ) (x : Level (n + k)) :
    ∑ s : Word k, ‖(wordMap n k s).adjoint x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  let p := ∑ s : Word k, wordMap n k s ((wordMap n k s).adjoint x)
  have pull (s : Word k) : (wordMap n k s).adjoint p = (wordMap n k s).adjoint x := by
    simp [p, map_sum, word_pull_push]
  have pairing (y : Level (n + k)) : (inner ℂ p y).re =
      ∑ s : Word k, (inner ℂ ((wordMap n k s).adjoint x) ((wordMap n k s).adjoint y)).re := by
    simp only [p, sum_inner, Complex.re_sum, ContinuousLinearMap.adjoint_inner_right]
  have self (u : Level n) : (inner ℂ u u).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have selfP : (inner ℂ p p).re = ‖p‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hp := pairing p
  simp only [pull, self, selfP] at hp
  have hx := pairing x
  simp only [self] at hx
  have hdiff := @norm_sub_sq ℂ _ _ _ _ p x
  change _ = ‖p‖ ^ 2 - 2 * (inner ℂ p x).re + ‖x‖ ^ 2 at hdiff
  nlinarith [sq_nonneg ‖p - x‖]

/-- §4. Bessel's inequality gives the mean-square estimate and the one-vector bad fraction. -/
theorem word_error_estimate (b k : ℕ) {f : H} (hf : ‖f - projection b f‖ ≤ 1 / 16) :
    dyadic k * (∑ s : Word k, (wordError b k f s) ^ 2) ≤
      ‖projection (b + 1 + k) f - projection b f‖ ^ 2 ∧
    ‖projection (b + 1 + k) f - projection b f‖ ^ 2 ≤ 1 / 256 ∧
    dyadic k * ((Finset.univ.filter fun s : Word k => 1 / 4 < wordError b k f s).card : ℝ)
      ≤ 1 / 16 := by
  classical
  let n := b + 1
  let N := n + k
  let u := iterInclusion n k (inclusion b (levelCoordinates b f))
  let z := levelCoordinates N f - u
  have hu : realize N u = projection b f := by
    change ((realize N).comp (iterInclusion n k)) (inclusion b (levelCoordinates b f)) = _
    rw [(word_geometry n k).2.2.2.2]
    exact DFunLike.congr_fun (realize_spec b).2.2.2 (levelCoordinates b f)
  have hz : ‖z‖ = ‖projection N f - projection b f‖ := by
    rw [← (realize_spec N).1.norm_map_of_map_zero (map_zero _) z]
    change ‖realize N (levelCoordinates N f - u)‖ = _
    rw [map_sub, hu]; rfl
  have h₁ : dyadic k * (∑ s : Word k, wordError b k f s ^ 2)
    ≤ ‖projection N f - projection b f‖ ^ 2 := by
    rw [word_mean_square, ← hz]; exact word_bessel n k z
  have hp : projection N (projection b f) = projection b f := by
    rw [← hu]
    have h := (realize N).isometry_iff_adjoint_comp_self.mp (realize_spec N).1
    change realize N (((realize N).adjoint.comp (realize N)) u) = _
    rw [h]; rfl
  have hnorm : ‖projection N f - projection b f‖ ≤ 1 / 16 := by
    calc _ = ‖projection N (f - projection b f)‖ := by rw [map_sub, hp]
         _ ≤ ‖f - projection b f‖ := ((projection N).le_opNorm _).trans
           (mul_le_of_le_one_left (norm_nonneg _) (projection_spec N).2.2.2.1)
         _ ≤ _ := hf
  have h₂ : ‖projection N f - projection b f‖ ^ 2 ≤ 1 / 256 := by
    nlinarith [sq_nonneg ‖projection N f - projection b f‖,
      norm_nonneg (projection N f - projection b f)]
  refine ⟨h₁, h₂, ?_⟩
  let bad := Finset.univ.filter fun s : Word k => 1 / 4 < wordError b k f s
  have hbound : bad.card * (1 / 16 : ℝ) ≤ ∑ s : Word k, wordError b k f s ^ 2 := by
    have H (s : Word k) : (if s ∈ bad then (1 / 16 : ℝ) else 0) ≤ wordError b k f s ^ 2 := by
      split_ifs with hs
      · have hb := (Finset.mem_filter.mp hs).2
        nlinarith [sq_nonneg (wordError b k f s - 1 / 4)]
      · exact sq_nonneg _
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun s _ => H s)
  have hd : 0 ≤ dyadic k := by unfold dyadic; positivity
  change dyadic k * bad.card ≤ _
  linarith [((mul_le_mul_of_nonneg_left hbound hd).trans (h₁.trans h₂))]

/-- §4. At least half the words pass both tests, with the constants in the proof. -/
theorem good_words_estimate (b k : ℕ) {f g : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1)
    (hc : BaseClose b f g) :
    1 / 2 ≤ dyadic k * ((goodWords b k f g).card : ℝ) ∧
    ∀ s ∈ goodWords b k f g,
      let v := wordVector (b + 1) k f s
      let w := wordVector (b + 1) k g s
      ‖v‖ ≤ 5 / 4 ∧ ‖w‖ ≤ 5 / 4 ∧
      15 / (16 * Real.sqrt 2) - 1 / 4 ≤
        min ‖((standardCopies (dim b)).J false).adjoint v‖
            ‖((standardCopies (dim b)).J true).adjoint w‖ ∧
      TestPair (standardCopies (dim b)) v w := by
  classical
  let G := goodWords b k f g
  let bad (x : H) := Finset.univ.filter fun s : Word k => 1 / 4 < wordError b k x s
  have cover : Gᶜ ⊆ bad f ∪ bad g := by
    intro s
    simp [G, goodWords, bad]
    grind
  have hc' : (2 : ℝ)^k ≤ (G.card : ℝ) + ((bad f).card + (bad g).card) := by
    have := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    have hcard := G.card_add_card_compl
    have size : Fintype.card (Word k) = 2^k := by simp [Word]
    rw [size] at hcard
    exact_mod_cast (show 2^k ≤ G.card + ((bad f).card + (bad g).card) by omega)
  have hd : 0 ≤ dyadic k := by unfold dyadic; positivity
  have factor : dyadic k * (2:ℝ)^k = 1 := by rw [dyadic, ← mul_pow]; norm_num
  have hcount := mul_le_mul_of_nonneg_left hc' hd
  rw [factor, mul_add, mul_add] at hcount
  have hbadf : dyadic k * (bad f).card ≤ 1 / 16 := (word_error_estimate b k hc.1).2.2
  have hbadg : dyadic k * (bad g).card ≤ 1 / 16 := (word_error_estimate b k hc.2).2.2
  refine ⟨by change 1 / 2 ≤ dyadic k * G.card; linarith, ?_⟩
  intro s hs
  obtain ⟨hfs, hgs⟩ := (Finset.mem_filter.mp hs).2
  have estimate (x : H) (sign : Bool) (hx : ‖x‖ = 1) (hx₀ : ‖x - projection b x‖ ≤ 1 / 16)
      (he : wordError b k x s ≤ 1 / 4) :
      ‖wordVector (b + 1) k x s‖ ≤ 5 / 4 ∧
        15 / (16 * Real.sqrt 2) - 1 / 4 ≤
          ‖((standardCopies (dim b)).J sign).adjoint (wordVector (b + 1) k x s)‖ := by
    let J := (standardCopies (dim b)).J sign
    let u := levelCoordinates b x
    let z := inclusion b u
    let v := wordVector (b + 1) k x s
    have hcoord : ‖u‖ = ‖projection b x‖ :=
      ((realize_spec b).1.norm_map_of_map_zero (map_zero _) u).symm
    have hu : ‖u‖ ≤ 1 := hcoord.le.trans (((projection b).le_opNorm x).trans
      (by simpa [hx] using (projection_spec b).2.2.2.1))
    have hlo : 15 / 16 ≤ ‖u‖ := by
      have := norm_sub_norm_le x (projection b x); linarith
    have hz : ‖z‖ = ‖u‖ := (inclusion_spec b 0 u).1.norm_map_of_map_zero (map_zero _) u
    change ‖v - z‖ ≤ 1 / 4 at he
    have hv : ‖v‖ ≤ 5 / 4 := by linarith [norm_sub_norm_le v z]
    have hJ : Isometry J := J.isometry_iff_adjoint_comp_self.mpr (by
      simpa only [J, ite_true] using copies_cross (standardCopies (dim b)) sign sign)
    have hJle : ‖J.adjoint‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]
      exact J.opNorm_le_bound zero_le_one fun y => by simp [hJ.norm_map_of_map_zero (map_zero J)]
    have hdiff : ‖J.adjoint v - J.adjoint z‖ ≤ 1 / 4 := by
      erw [← J.adjoint.map_sub v z]; exact ((J.adjoint.le_opNorm _).trans (mul_le_of_le_one_left
        (norm_nonneg _) hJle)).trans he
    have hsplit : J.adjoint z = (Real.sqrt 2)⁻¹ • u := by
      change ((standardCopies (dim b)).J sign).adjoint ((Real.sqrt 2)⁻¹ • (((standardCopies (dim
        b)).J false) u + ((standardCopies (dim b)).J true) u)) = _
      simp only [
        ContinuousLinearMap.map_smul_of_tower, map_add, copies_pull_push]
      cases sign <;> simp
    have heq : ‖J.adjoint z‖ = (Real.sqrt 2)⁻¹ * ‖u‖ := by
      rw [hsplit, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hzlo : 15 / (16 * Real.sqrt 2) ≤ (Real.sqrt 2)⁻¹ * ‖u‖ := by
      calc _ = (Real.sqrt 2)⁻¹ * (15 / 16) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
    have hrev := norm_sub_norm_le (J.adjoint z) (J.adjoint v)
    rw [norm_sub_rev (J.adjoint z)] at hrev
    exact ⟨hv, by change _ ≤ ‖J.adjoint v‖; linarith⟩
  obtain ⟨fv, fv₀⟩ := estimate f false hf hc.1 hfs
  obtain ⟨gw, gw₀⟩ := estimate g true hg hc.2 hgs
  have hsqrt : 1 / 4 ≤ 15 / (16 * Real.sqrt 2) - 1 / 4 := by
    have hp : 0 < Real.sqrt 2 := by positivity
    have hlt : Real.sqrt 2 ≤ 15 / 8 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hh : (1 / 2 : ℝ) ≤ 15 / (16 * Real.sqrt 2) := (le_div_iff₀ (by positivity)).mpr (by
      linarith)
    linarith
  exact ⟨fv, gw, le_min fv₀ gw₀, ⟨fv.trans (by norm_num), gw.trans (by norm_num), hsqrt.trans fv₀,
    hsqrt.trans gw₀⟩⟩

/-- §4. Pairing a block sum is exactly the average of its word pairings. -/
theorem word_pairing (n k : ℕ) (B : Word k → LevelOp n) (f g : H) :
    (inner ℂ (wordSum n k B (levelCoordinates (n + k) f)) (levelCoordinates (n + k) g)).re =
      dyadic k * ∑ s : Word k, (inner ℂ (B s (wordVector n k f s)) (wordVector n k g s)).re := by
  simp only [wordSum, sum_apply, sum_inner, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [corner, ContinuousLinearMap.comp_apply]
  rw [← (wordMap n k s).adjoint_inner_right]
  simp only [wordVector, ← Complex.coe_smul (wordScale k), map_smul, inner_smul_left,
    inner_smul_right,
    Complex.conj_ofReal, Complex.re_ofReal_mul]
  linear_combination -(dyadic_mul_wordScale_sq k) * (inner ℂ ((B s) ((wordMap n k s).adjoint
    (levelCoordinates (n + k) f))) ((wordMap n k s).adjoint (levelCoordinates (n + k) g))).re

/-- §4. Select a mixing operator on every good word and zero on every other word. -/
theorem mixing_family {a : Stages} (ha : Admissible a) (b k : ℕ) {f g : H}
    (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hc : BaseClose b f g) :
    ∃ B : Word k → LevelOp (b + 1),
      (∀ s, B s ∈ idealBall (a.t (b + 1))) ∧
      (∀ s ∈ goodWords b k f g, a.μ (b + 1) ≤
        (inner ℂ (B s (wordVector (b + 1) k f s)) (wordVector (b + 1) k g s)).re) ∧
      (∀ s ∉ goodWords b k f g, B s = 0) ∧ a.μ (b + 1) / 2 ≤
        (inner ℂ (wordSum (b + 1) k B (levelCoordinates (b + 1 + k) f))
          (levelCoordinates (b + 1 + k) g)).re := by
  classical
  let G := goodWords b k f g
  let v := wordVector (b + 1) k f
  let w := wordVector (b + 1) k g
  let score (s : Word k) (B : LevelOp (b + 1)) := (inner ℂ (B (v s)) (w s)).re
  obtain ⟨hcard, htest⟩ := good_words_estimate b k hf hg hc
  have pick (s : Word k) : ∃ A ∈ idealBall (a.t (b + 1)),
      (s ∈ G → a.μ (b + 1) ≤ score s A) ∧ (s ∉ G → A = 0) := by
    by_cases h : s ∈ G
    · obtain ⟨A, hA, hs⟩ := (ha.step b).mix _ _ (htest s h).2.2.2
      exact ⟨A, hA, fun _ => hs, fun hn => False.elim (hn h)⟩
    · exact ⟨0, ⟨by simp, (squareIdeal _).zero_mem⟩, fun hs => False.elim (h hs), fun _ => rfl⟩
  choose B hB hgood hbad using pick
  refine ⟨B, hB, hgood, hbad, ?_⟩
  rw [word_pairing]
  have major : ∀ s, (if s ∈ G then a.μ (b + 1) else 0) ≤ score s (B s) := by
    intro s
    by_cases hs : s ∈ G
    · simpa [hs] using hgood s hs
    · simp [hs, hbad s hs, score]
  have hsum : (G.card : ℝ) * a.μ (b + 1) ≤ ∑ s, score s (B s) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun s _ => major s)
  have hd : 0 ≤ dyadic k := by unfold dyadic; positivity
  calc a.μ (b + 1) / 2 = (1 / 2) * a.μ (b + 1) := by ring
       _ ≤ (dyadic k * G.card) * a.μ (b + 1) := mul_le_mul_of_nonneg_right hcard (ha.step
         b).margin_pos.le
       _ = dyadic k * (G.card * a.μ (b + 1)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hsum hd

private theorem pairing_difference {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S T : Op ℂ E) (x y : E) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (inner ℂ (S x) y).re - (inner ℂ (T x) y).re ≤ ‖S - T‖ := by
  rw [← Complex.sub_re, ← inner_sub_left]
  calc _ ≤ ‖(S - T) x‖ * ‖y‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm ..)
       _ ≤ ‖(S - T) x‖ := mul_le_of_le_one_right (norm_nonneg _) hy
       _ ≤ ‖S - T‖ := ((S - T).le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)

/-- §4. The last displayed bound in the paper, before letting N tend to infinity. -/
theorem cyclicity_lower_bound {a : Stages} (ha : Admissible a) (b k : ℕ) {f g : H}
    (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hc : BaseClose b f g) :
    ∃ A : idealBall (a.t (b + 1 + k)),
      a.μ (b + 1) / 2 - (∑ j ∈ Finset.range (k + 1), budget a.μ (b + 2 + j)) -
        ‖f - projection (b + 1 + k) f‖ - ‖g - projection (b + 1 + k) g‖ ≤
        (inner ℂ ((aeval (limitOp ha) (qRep A)) f) g).re := by
  let n := b + 1
  let N := n + k
  let v := levelCoordinates N f
  let w := levelCoordinates N g
  obtain ⟨B, hB, _, _, hmix⟩ := mixing_family ha b k hf hg hc
  obtain ⟨A, hA, herr⟩ := word_sum_approximation ha n k (by omega) B hB
  let A' : idealBall (a.t N) := ⟨A, hA⟩
  refine ⟨A', ?_⟩
  let C := wordSum n k B
  have coord_le (x : H) (hx : ‖x‖ = 1) : ‖levelCoordinates N x‖ ≤ 1 := by
    rw [← (realize_spec N).1.norm_map_of_map_zero (map_zero _) (levelCoordinates N x)]
    exact ((projection N).le_opNorm x).trans (by simpa [hx] using (projection_spec N).2.2.2.1)
  have he₁ := pairing_difference C A v w (coord_le f hf) (coord_le g hg)
  rw [norm_sub_rev C A] at he₁
  have haction : hat N A (projection N f) = realize N (A v) := (hat_spec N A).1 0 v
  have hpair : inner ℂ (hat N A (projection N f)) g = inner ℂ (A v) w := by
    rw [haction, ← (realize N).adjoint_inner_right]; rfl
  have hhat : ‖hat N A‖ ≤ 1 := (hat_spec N A).2.1.le.trans hA.1
  have he₂ : (inner ℂ (hat N A (projection N f)) g).re - (inner ℂ (hat N A f) g).re ≤
      ‖f - projection N f‖ := by
    rw [← Complex.sub_re, ← inner_sub_left, ← map_sub]
    calc _ ≤ ‖hat N A (projection N f - f)‖ * ‖g‖ :=
            (Complex.re_le_norm _).trans (norm_inner_le_norm ..)
         _ ≤ ‖f - projection N f‖ := by
            rw [hg, mul_one, norm_sub_rev f]
            exact ((hat N A).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hhat)
  rw [hpair] at he₂
  have he₃ := pairing_difference (hat N A) (aeval (limitOp ha) (qRep A')) f g hf.le hg.le
  rw [norm_sub_rev (hat N A)] at he₃
  have herr₃ := (limit_polynomial_estimate ha N A').1.trans (limit_polynomial_estimate ha N A').2
  change a.μ n / 2 ≤ (inner ℂ (C v) w).re at hmix
  change ‖A - C‖ ≤ _ at herr
  change ‖aeval (limitOp ha) (qRep A') - hat N A‖ ≤ budget a.μ (N + 1) at herr₃
  change a.μ n / 2 - _ - ‖f - projection N f‖ - ‖g - projection N g‖ ≤ _
  rw [Finset.sum_range_succ]
  have hi : b + 2 + k = N + 1 := by dsimp [N, n]; omega
  rw [hi]
  linarith [norm_nonneg (g - projection N g)]

/-- §4. With the base fixed the final real pairing is eventually strictly positive. -/
theorem eventually_positive_pairing {a : Stages} (ha : Admissible a) (b : ℕ) {f g : H}
    (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hc : BaseClose b f g) :
    ∀ᶠ k in atTop, ∃ A : idealBall (a.t (b + 1 + k)),
      0 < (inner ℂ ((aeval (limitOp ha) (qRep A)) f) g).re := by
  have hμ := (ha.step b).margin_pos
  have shift : Tendsto (fun k : ℕ => b + 1 + k) atTop atTop := by
    simpa [Nat.add_comm] using tendsto_add_atTop_nat (b + 1)
  have small (x : H) : ∀ᶠ k in atTop, ‖x - projection (b + 1 + k) x‖ < a.μ (b + 1) / 8 := by
    simpa [Function.comp_def, dist_eq_norm, norm_sub_rev] using
      Metric.tendsto_nhds.mp (((projection_spec 0).2.2.2.2.2 x).comp shift)
        _ (div_pos hμ (by norm_num : (0 : ℝ) < 8))
  filter_upwards [small f, small g] with k hkf hkg
  obtain ⟨A, hA⟩ := cyclicity_lower_bound ha b k hf hg hc
  exact ⟨A, by linarith [budget_interval ha (b + 1) (k + 1)]⟩

/-- §4. The orbit separates every pair of unit vectors. -/
theorem separating_polynomial {a : Stages} (ha : Admissible a) {f g : H}
    (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) :
    ∃ q : ℂ[X], inner ℂ ((aeval (limitOp ha) q) f) g ≠ 0 := by
  obtain ⟨b, hb⟩ := exists_close_base f g
  obtain ⟨k, A, hA⟩ := (eventually_positive_pairing ha b hf hg hb).exists
  exact ⟨qRep A, fun hz => by simp [hz] at hA⟩

/-- §4. The orthogonal complement of the polynomial orbit vanishes. -/
theorem orbit_orthogonal_eq_bot {a : Stages} (ha : Admissible a) {f : H} (hf : f ≠ 0) :
    (Submodule.span ℂ (orbit (limitOp ha) f)).orthogonal = ⊥ := by
  refine bot_unique fun g hg => ?_
  by_contra hbot
  have hg₀ : g ≠ 0 := by simpa using hbot
  let c (x : H) : ℂ := ((‖x‖⁻¹ : ℝ) : ℂ)
  have unit (x : H) (hx : x ≠ 0) : ‖c x • x‖ = 1 := by simp [c, norm_smul, hx]
  obtain ⟨q, hq⟩ := separating_polynomial ha (unit f hf) (unit g hg₀)
  have hz : inner ℂ ((aeval (limitOp ha) q) f) g = 0 :=
    (Submodule.mem_orthogonal _ _).mp hg _ (Submodule.subset_span ⟨q, rfl⟩)
  exact hq (by simp [inner_smul_left, inner_smul_right, hz])

/-- §4. Density of the polynomial orbit for every nonzero vector of the constructed limit. -/
theorem limit_cyclic {a : Stages} (ha : Admissible a) {f : H} (hf : f ≠ 0) :
    Cyclic (limitOp ha) f := by
  obtain ⟨M, hM, hleast⟩ := closure_orbit_least (limitOp ha) f
  have hspan : Submodule.span ℂ (orbit (limitOp ha) f) ≤ M :=
    Submodule.span_le.mpr (by rw [hM]; exact subset_closure)
  have htop : (Submodule.span ℂ (orbit (limitOp ha) f)).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, orbit_orthogonal_eq_bot ha hf]
    simp
  have heq : M = ⊤ := top_unique (htop ▸ Submodule.topologicalClosure_minimal _ hspan hleast.1.1.1)
  exact dense_iff_closure_eq.mpr (by rw [← hM, heq]; rfl)

end PositiveInvariantSubspace

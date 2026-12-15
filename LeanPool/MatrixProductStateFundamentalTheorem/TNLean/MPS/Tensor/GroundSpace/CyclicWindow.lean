/-
Copyright (c) 2025 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Tensor.GroundSpace.IntersectionProperty

/-!
# Cyclic window restrictions for periodic MPS chains

Restriction of an N-site quantum state on a periodic chain to a cyclic window of
L consecutive sites, with the cyclic-window support and overlap relation and the
bound that each length-L cyclic window overlaps at most \(2(L-1)\) others when
\(2L \le N\).

## Main results

* `MPSTensor.contiguousRestrictₗ_groundSpaceMap_mem_groundSpace` — contiguous
  restrictions preserve open-boundary MPS vectors.
* `MPSTensor.contiguous_mem_groundSpace` — iterated intersection:
  non-wrapping window conditions imply membership in the open-chain ground space.
* `MPSTensor.cyclicWindowSupport` and `MPSTensor.cyclicWindowsOverlap` — the
  support and overlap predicate for translated cyclic windows.
* `MPSTensor.cyclicWindowsOverlap_twoSite_cases` — two length-two windows
  overlap only when their starting sites agree or are cyclic neighbors.
* `MPSTensor.cyclicWindowsOverlap_card_le` — each cyclic window overlaps at most
  \(2 * (L - 1)\) other cyclic windows when \(2 * L ≤ N\).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-! ### Contiguous (non-wrapping) window extraction -/

/-- Assemble an N-site configuration by placing the word \(\sigma\) at
contiguous sites \([s, s+1, \ldots, s+M-1]\) and using \(\tau\) for the remaining
sites. -/
def contiguousCfg {N : ℕ} (s M : ℕ)
    (σ : Fin M → α) (τ : Fin N → α) : Fin N → α :=
  fun k => if h : s ≤ k.val ∧ k.val < s + M
           then σ ⟨k.val - s, by omega⟩
           else τ k

/-- Linear restriction to a contiguous block \([s, s+1, \ldots, s+M-1]\). -/
def contiguousRestrictₗ {N : ℕ} (s M : ℕ) (_hsM : s + M ≤ N)
    (τ : Fin N → α) : NSiteSpace α N →ₗ[ℂ] NSiteSpace α M where
  toFun ψ σ := ψ (contiguousCfg s M σ τ)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

omit [DecidableEq α] [Fintype α] in
@[simp]
theorem contiguousRestrictₗ_apply {N : ℕ} (s M : ℕ) (hsM : s + M ≤ N)
    (τ : Fin N → α) (ψ : NSiteSpace α N) (σ : Fin M → α) :
    contiguousRestrictₗ s M hsM τ ψ σ = ψ (contiguousCfg s M σ τ) := rfl

omit [DecidableEq α] [Fintype α] in
/-- Restricting an open-boundary MPS vector to a contiguous window gives an
open-boundary MPS vector on that window.

Let \(w_L=(τ_0,\ldots,τ_{s-1})\) and
\(w_R=(τ_{s+L},\ldots,τ_{N-1})\) be the fixed words to the left and right of
the window. The concrete boundary-matrix identity is
\[
  \operatorname{Res}_{s,L}^{τ}\Gamma_N(X)
    = \Gamma_L\!\left(A^{w_R} X A^{w_L}\right).
\]
This is the nonwrapping restriction in Nachtergaele,
arXiv:cond-mat/9410110, equation (3.12). -/
theorem contiguousRestrictₗ_groundSpaceMap_mem_groundSpace
    {A : MPTensor α (Fin D)} {s L N : ℕ} (hsL : s + L ≤ N)
    (τ : Fin N → α) (X : Matrix (Fin D) (Fin D) ℂ) :
    contiguousRestrictₗ s L hsL τ (groundSpaceMap A N X) ∈ groundSpace A L := by
  rw [groundSpace, LinearMap.mem_range]
  let leftWord : List α := List.ofFn fun k : Fin s => τ ⟨k.val, by omega⟩
  let rightWord : List α := List.ofFn fun k : Fin (N - (s + L)) =>
    τ ⟨s + L + k.val, by omega⟩
  refine ⟨Kraus.evalWord A rightWord * X * Kraus.evalWord A leftWord, ?_⟩
  ext σ
  simp only [contiguousRestrictₗ_apply, groundSpaceMap_apply]
  have hlist :
      List.ofFn (contiguousCfg s L σ τ) = leftWord ++ List.ofFn σ ++ rightWord := by
    rw [List.ofFn_congr (show N = (s + L) + (N - (s + L)) by omega), List.ofFn_add,
      List.ofFn_add]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (List.ofFn_inj.mpr (funext fun k => ?_))
      (List.ofFn_inj.mpr (funext fun k => ?_))) (List.ofFn_inj.mpr (funext fun k => ?_))
    · exact dite_eq_right (by simp)
    · simp [contiguousCfg]
    · exact dite_eq_right (by simp)
  rw [hlist, Kraus.evalWord_append, Kraus.evalWord_append]
  calc
    Matrix.trace (Kraus.evalWord A (List.ofFn σ) *
        (Kraus.evalWord A rightWord * X * Kraus.evalWord A leftWord)) =
        Matrix.trace ((Kraus.evalWord A (List.ofFn σ) * (Kraus.evalWord A rightWord * X)) *
          Kraus.evalWord A leftWord) := by
      rw [← Matrix.mul_assoc]
    _ = Matrix.trace (Kraus.evalWord A leftWord *
        (Kraus.evalWord A (List.ofFn σ) * (Kraus.evalWord A rightWord * X))) :=
      Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((Kraus.evalWord A leftWord * Kraus.evalWord A (List.ofFn σ) *
        Kraus.evalWord A rightWord) * X) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc]

omit [DecidableEq α] [Fintype α] in
/-- The contiguous config at position 0 with M = N covers all sites. -/
theorem contiguousCfg_zero_full {N : ℕ} (σ : Fin N → α) (τ : Fin N → α) :
    contiguousCfg (N := N) 0 N σ τ = σ := by
  ext ⟨k, hk⟩
  simp only [contiguousCfg, Nat.zero_le, true_and]
  simp [hk]

omit [DecidableEq α] [Fintype α] in
/-- Restricting the last site of a contiguous \((M+1)\)-block peels off
the rightmost site and extends the outside config. -/
theorem contiguousRestrictₗ_restrictLast {N : ℕ} (s M : ℕ) (hsM1 : s + (M + 1) ≤ N)
    (τ : Fin N → α) (ψ : NSiteSpace α N) (j : α) :
    restrictLast (contiguousRestrictₗ s (M + 1) hsM1 τ ψ) j =
    contiguousRestrictₗ s M (by omega) (Function.update τ ⟨s + M, by omega⟩ j) ψ := by
  ext σ
  simp only [restrictLast_apply, contiguousRestrictₗ_apply]
  congr 1; ext ⟨k, hk⟩
  simp only [contiguousCfg]
  by_cases hwin : s ≤ k ∧ k < s + M
  · -- k is in the smaller window [s, s+M)
    rw [dite_eq_left (show s ≤ k ∧ k < s + (M + 1) from by omega), dite_eq_left hwin]
    have hcast : (⟨k - s, by omega⟩ : Fin (M + 1)) =
        Fin.castSucc (⟨k - s, by omega⟩ : Fin M) := by
      ext; simp [Fin.castSucc]
    rw [hcast, Fin.snoc_castSucc]
  · by_cases hbdy : k = s + M
    · -- k is at position s+M (the site being peeled off)
      rw [dite_eq_left (show s ≤ k ∧ k < s + (M + 1) from by omega), dite_eq_right hwin]
      have hlast : (⟨k - s, by omega⟩ : Fin (M + 1)) = Fin.last M := by
        ext; simp [Fin.last]; omega
      rw [hlast, Fin.snoc_last]
      simp [Function.update, hbdy]
    · -- k is outside both windows
      rw [dite_eq_right (show ¬(s ≤ k ∧ k < s + (M + 1)) from by omega), dite_eq_right hwin]
      simp [Function.update, show ¬(k = s + M) from hbdy]

omit [DecidableEq α] [Fintype α] in
/-- Restricting the first site of a contiguous \((M+1)\)-block peels off
the leftmost site and shifts the window start. -/
theorem contiguousRestrictₗ_restrictFirst {N : ℕ} (s M : ℕ) (hsM1 : s + (M + 1) ≤ N)
    (τ : Fin N → α) (ψ : NSiteSpace α N) (i : α) :
    restrictFirst (contiguousRestrictₗ s (M + 1) hsM1 τ ψ) i =
    contiguousRestrictₗ (s + 1) M (by omega) (Function.update τ ⟨s, by omega⟩ i) ψ := by
  ext σ
  simp only [restrictFirst_apply, contiguousRestrictₗ_apply]
  congr 1; ext ⟨k, hk⟩
  simp only [contiguousCfg]
  by_cases hwin : s + 1 ≤ k ∧ k < s + 1 + M
  · -- k is in the shifted window [s+1, s+1+M)
    rw [dite_eq_left (show s ≤ k ∧ k < s + (M + 1) from by omega), dite_eq_left hwin]
    have hsucc : (⟨k - s, by omega⟩ : Fin (M + 1)) =
        Fin.succ (⟨k - (s + 1), by omega⟩ : Fin M) := by
      ext; simp; omega
    rw [hsucc, Fin.cons_succ]
  · by_cases hbdy : k = s
    · -- k is at position s (the site being peeled off)
      rw [dite_eq_left (show s ≤ k ∧ k < s + (M + 1) from by omega), dite_eq_right hwin]
      have hzero : (⟨k - s, by omega⟩ : Fin (M + 1)) = 0 := by
        ext; simp; omega
      rw [hzero, Fin.cons_zero]
      simp [Function.update, hbdy]
    · -- k is outside both windows
      rw [dite_eq_right (show ¬(s ≤ k ∧ k < s + (M + 1)) from by omega), dite_eq_right hwin]
      simp [Function.update, show ¬(k = s) from hbdy]

/-! ### Iterated intersection: non-wrapping windows → open-chain membership -/

omit [DecidableEq α] [Fintype α] in
/-- If an \(N\)-site state \(ψ\) satisfies the \(L\)-site ground condition at all
non-wrapping contiguous positions \(s\) (meaning \(s + L ≤ N\)), then
\(ψ \in G_N(A)\) (the open-chain ground space).

The proof works by induction on \(k\) from \(0\) to \(N - L\): at each step, two
adjacent windows of size \(L + k\) at positions \(s\) and \(s + 1\) are combined
via the intersection property to form a window of size \(L + k + 1\).

**Hypotheses:** \(L ≥ 2\) (from the intersection property) and \(L ≤ N\). -/
theorem contiguous_mem_groundSpace [Finite α] {A : MPTensor α (Fin D)} (hA : Kraus.IsInjective A)
    {L N : ℕ} (hL : 1 < L) (hLN : L ≤ N) [Nonempty α]
    {ψ : NSiteSpace α N}
    (hwindow : ∀ (s : ℕ) (hs : s + L ≤ N)
      (τ : Fin N → α),
        contiguousRestrictₗ s L hs τ ψ ∈ groundSpace A L) :
    ψ ∈ groundSpace A N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  -- Prove the stronger claim parametrized by M: for L ≤ M ≤ N, every
  -- contiguous restriction of size M lies in groundSpace A M.
  suffices claim : ∀ (M : ℕ) (hLM : L ≤ M) (hMN : M ≤ N)
      (s : ℕ) (hs : s + M ≤ N) (τ : Fin N → α),
        contiguousRestrictₗ s M hs τ ψ ∈ groundSpace A M by
    -- Apply at M = N, s = 0 to get ψ ∈ G_N
    have h0 := claim N hLN le_rfl 0 (by omega) (fun _ => Classical.arbitrary α)
    rwa [show (contiguousRestrictₗ 0 N (by omega) (fun _ => Classical.arbitrary α) ψ) = ψ from by
      ext σ; simp [contiguousRestrictₗ_apply, contiguousCfg_zero_full]] at h0
  -- By strong induction on M
  intro M
  induction M with
  | zero => intro hLM; omega
  | succ M ih =>
    intro hLM hMN s hs τ
    by_cases hbase : M + 1 ≤ L
    · -- M + 1 = L (base case)
      have : M + 1 = L := by omega
      subst this
      exact hwindow s hs τ
    · -- M ≥ L, so intersection property applies
      push Not at hbase
      apply groundSpace_intersection hA (show 1 < M from by omega)
      · -- InLeftGround: restrict the last site
        intro j
        rw [contiguousRestrictₗ_restrictLast]
        exact ih (by omega) (by omega) s (by omega) _
      · -- InRightGround: restrict the first site
        intro i
        rw [contiguousRestrictₗ_restrictFirst]
        exact ih (by omega) (by omega) (s + 1) (by omega) _

omit [DecidableEq α] [Fintype α] in
/-- Open-chain iteration for a family of subspaces.

If every length-\(L\) contiguous interval of an \(N\)-site state lies in \(S_L\), and
the intersections
\[
  \mathbb C^d\otimes S_M \cap S_M\otimes \mathbb C^d = S_{M+1}
\]
hold for all \(M\ge L\), then the state lies in \(S_N\). This is the
open-segment iteration used in PGVWC07, Theorem 12, before the periodic-chain
conclusion. -/
theorem contiguous_mem_of_restriction_intersection_submodules [Finite α]
    (S : (M : ℕ) → Submodule ℂ (NSiteSpace α M))
    {L N : ℕ} (hL : 0 < L) (hLN : L ≤ N) [Nonempty α]
    (hstep : ∀ M : ℕ, L ≤ M →
      ((⨅ b : α, (S M).comap (restrictLastₗ b)) ⊓
        (⨅ a : α, (S M).comap (restrictFirstₗ a))) = S (M + 1))
    {ψ : NSiteSpace α N}
    (hwindow : ∀ (s : ℕ) (hs : s + L ≤ N) (τ : Fin N → α),
      contiguousRestrictₗ s L hs τ ψ ∈ S L) :
    ψ ∈ S N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  suffices claim : ∀ (M : ℕ) (hLM : L ≤ M) (hMN : M ≤ N)
      (s : ℕ) (hs : s + M ≤ N) (τ : Fin N → α),
        contiguousRestrictₗ s M hs τ ψ ∈ S M by
    have h0 := claim N hLN le_rfl 0 (by omega) (fun _ => Classical.arbitrary α)
    rwa [show (contiguousRestrictₗ 0 N (by omega) (fun _ => Classical.arbitrary α) ψ) = ψ from by
      ext σ
      simp [contiguousRestrictₗ_apply, contiguousCfg_zero_full]] at h0
  intro M
  induction M with
  | zero => intro hLM; omega
  | succ M ih =>
      intro hLM hMN s hs τ
      by_cases hbase : M + 1 ≤ L
      · have : M + 1 = L := by omega
        subst this
        exact hwindow s hs τ
      · push Not at hbase
        have hLM' : L ≤ M := by omega
        have hlast : ∀ b : α,
            restrictLast (contiguousRestrictₗ s (M + 1) hs τ ψ) b ∈ S M := by
          intro b
          rw [contiguousRestrictₗ_restrictLast]
          exact ih hLM' (by omega) s (by omega) _
        have hfirst : ∀ a : α,
            restrictFirst (contiguousRestrictₗ s (M + 1) hs τ ψ) a ∈ S M := by
          intro a
          rw [contiguousRestrictₗ_restrictFirst]
          exact ih hLM' (by omega) (s + 1) (by omega) _
        have hmem : contiguousRestrictₗ s (M + 1) hs τ ψ ∈
            ((⨅ b : α, (S M).comap (restrictLastₗ b)) ⊓
              (⨅ a : α, (S M).comap (restrictFirstₗ a))) := by
          rw [Submodule.mem_inf]
          constructor
          · simp only [Submodule.mem_iInf, Submodule.mem_comap]
            exact hlast
          · simp only [Submodule.mem_iInf, Submodule.mem_comap]
            exact hfirst
        rwa [hstep M hLM'] at hmem

/-! ### Cyclic window extraction -/

/-- The site obtained by moving \(r\) steps clockwise from \(i\) on the cyclic chain. -/
def cyclicForwardSite {N : ℕ} (i : Fin N) (r : ℕ) : Fin N :=
  ⟨(i.val + r) % N, Nat.mod_lt _ (Fin.pos i)⟩

/-- The site obtained by moving \(r\) steps counterclockwise from \(i\) on the cyclic chain. -/
def cyclicBackwardSite {N : ℕ} (i : Fin N) (r : ℕ) : Fin N :=
  ⟨(i.val + N - r % N) % N, Nat.mod_lt _ (Fin.pos i)⟩

/-- The support of the length-\(L\) cyclic window starting at \(i\), represented as the
finite set of sites reached from \(i\) by offsets below \(L\), modulo the chain
length.  If \(L\) is larger than the chain length, repeated visits to a site are
counted only once; the parent-Hamiltonian applications use \(L ≤ N\). -/
def cyclicWindowSupport (N L : ℕ) (i : Fin N) : Finset (Fin N) :=
  (Finset.range L).image fun r => cyclicForwardSite i r

/-- Cyclic-window overlap predicate for length-\(L\) windows on `Fin N`.

Two windows overlap when their cyclic supports share at least one site.  This is
the locality relation for translated local terms at the two starting sites.  In
row-cardinality estimates, the diagonal term j = i is excluded. -/
def cyclicWindowsOverlap (N L : ℕ) (i j : Fin N) : Prop :=
  ∃ k : Fin N, k ∈ cyclicWindowSupport N L i ∧ k ∈ cyclicWindowSupport N L j

/-- Cyclic-window overlap is symmetric. -/
theorem cyclicWindowsOverlap_comm (N L : ℕ) (i j : Fin N) :
    cyclicWindowsOverlap N L i j ↔ cyclicWindowsOverlap N L j i := by
  constructor
  · rintro ⟨k, hki, hkj⟩
    exact ⟨k, hkj, hki⟩
  · rintro ⟨k, hkj, hki⟩
    exact ⟨k, hki, hkj⟩

/-- Two length-two cyclic windows can overlap only when their starting sites
coincide or are cyclic nearest neighbors.

This is the finite-chain form of the source observation that, for
nearest-neighbor terms, the only interacting translates are \(P_2\) and
\(\tau_{\pm 1}(P_2)\). -/
theorem cyclicWindowsOverlap_twoSite_cases {N : ℕ} {i j : Fin N}
    (h : cyclicWindowsOverlap N 2 i j) :
    j = i ∨ j = cyclicForwardSite i 1 ∨ i = cyclicForwardSite j 1 := by
  rcases h with ⟨k, hki, hkj⟩
  rw [cyclicWindowSupport] at hki hkj
  rcases Finset.mem_image.mp hki with ⟨ri, hri, hri_eq⟩
  rcases Finset.mem_image.mp hkj with ⟨rj, hrj, hrj_eq⟩
  have hri_cases : ri = 0 ∨ ri = 1 := by
    have hri_lt : ri < 2 := by simpa using hri
    omega
  have hrj_cases : rj = 0 ∨ rj = 1 := by
    have hrj_lt : rj < 2 := by simpa using hrj
    omega
  rcases hri_cases with rfl | rfl <;> rcases hrj_cases with rfl | rfl
  · have hij : i = j := by
      apply Fin.ext
      have hval : i.val % N = j.val % N := by
        simpa [cyclicForwardSite] using congrArg Fin.val (hri_eq.trans hrj_eq.symm)
      have hmodi : i.val % N = i.val := Nat.mod_eq_of_lt i.isLt
      have hmodj : j.val % N = j.val := Nat.mod_eq_of_lt j.isLt
      rwa [hmodi, hmodj] at hval
    exact Or.inl hij.symm
  · have hij : i = cyclicForwardSite j 1 := by
      apply Fin.ext
      have hval : i.val % N = (j.val + 1) % N := by
        simpa [cyclicForwardSite] using congrArg Fin.val (hri_eq.trans hrj_eq.symm)
      have hmodi : i.val % N = i.val := Nat.mod_eq_of_lt i.isLt
      rwa [hmodi] at hval
    exact Or.inr (Or.inr hij)
  · have hji : j = cyclicForwardSite i 1 := by
      apply Fin.ext
      have hval : j.val % N = (i.val + 1) % N := by
        simpa [cyclicForwardSite] using congrArg Fin.val (hri_eq.trans hrj_eq.symm).symm
      have hmodj : j.val % N = j.val := Nat.mod_eq_of_lt j.isLt
      rwa [hmodj] at hval
    exact Or.inr (Or.inl hji)
  · have hsucc : cyclicForwardSite i 1 = cyclicForwardSite j 1 :=
      hri_eq.trans hrj_eq.symm
    have hval : (i.val + 1) % N = (j.val + 1) % N := by
      simpa [cyclicForwardSite] using congrArg Fin.val hsucc
    have hij : i = j := by
      apply Fin.ext
      by_cases hi : i.val + 1 < N
      · have hmodi : (i.val + 1) % N = i.val + 1 := Nat.mod_eq_of_lt hi
        by_cases hj : j.val + 1 < N
        · have hmodj : (j.val + 1) % N = j.val + 1 := Nat.mod_eq_of_lt hj
          omega
        · have hjN : j.val + 1 = N := by omega
          have hmodj : (j.val + 1) % N = 0 := by rw [hjN, Nat.mod_self]
          omega
      · have hiN : i.val + 1 = N := by omega
        have hmodi : (i.val + 1) % N = 0 := by rw [hiN, Nat.mod_self]
        by_cases hj : j.val + 1 < N
        · have hmodj : (j.val + 1) % N = j.val + 1 := Nat.mod_eq_of_lt hj
          omega
        · have hjN : j.val + 1 = N := by omega
          omega
    exact Or.inl hij.symm

/-- The cyclic-window overlap relation is decidable on a finite chain. -/
instance cyclicWindowsOverlapDecidableRel (N L : ℕ) :
    DecidableRel (cyclicWindowsOverlap N L) := by
  intro i j
  unfold cyclicWindowsOverlap
  exact Fintype.decidableExistsFintype

/-- Clockwise neighbours of the cyclic window starting at \(i\) that can overlap it
properly. -/
private def cyclicWindowClockwiseNeighbours (N L : ℕ) (i : Fin N) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin (L - 1))).image fun r => cyclicForwardSite i (r.val + 1)

/-- Counterclockwise neighbours of the cyclic window starting at \(i\) that can
overlap it properly. -/
private def cyclicWindowCounterclockwiseNeighbours (N L : ℕ) (i : Fin N) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin (L - 1))).image fun r => cyclicBackwardSite i (r.val + 1)

/-- Assemble an N-site configuration from a cyclic window at position \(i\)
(covering sites \(i, i+1, \ldots, i+L-1 \bmod N\)) and outside values \(\tau\).
Site \(k\) gets the window value \(\sigma(\mathrm{offset})\), where
\(\mathrm{offset} = (k - i + N) \bmod N\), if \(\mathrm{offset} < L\);
otherwise it gets \(\tau(k)\). -/
def cyclicCfg {α : Type*} {N : ℕ} (_hN : 0 < N) (L : ℕ)
    (i : Fin N) (σ : Fin L → α) (τ : Fin N → α) : Fin N → α :=
  fun k =>
    if h : (k.val + N - i.val) % N < L
    then σ ⟨(k.val + N - i.val) % N, h⟩
    else τ k

/-- If a site has cyclic offset \(r\) from \(i\), then it is the site \(i + r\)
modulo \(N\). -/
theorem eq_cyclic_site_of_offset_eq {N : ℕ} (hN : 0 < N) {i k : Fin N} {r : ℕ}
    (h : (k.val + N - i.val) % N = r) :
    k = ⟨(i.val + r) % N, Nat.mod_lt _ hN⟩ := by
  ext
  by_cases hik : i.val ≤ k.val
  · have hoff : (k.val + N - i.val) % N = k.val - i.val := by
      have hsum : k.val + N - i.val = k.val - i.val + N := by omega
      rw [hsum, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    have hr_eq : r = k.val - i.val := by omega
    have hsum : i.val + r = k.val := by omega
    have hmod : (i.val + r) % N = k.val := by
      rw [hsum]
      exact Nat.mod_eq_of_lt k.isLt
    exact hmod.symm
  · have hoff : (k.val + N - i.val) % N = k.val + N - i.val := by
      exact Nat.mod_eq_of_lt (by omega)
    have hsum : i.val + r = k.val + N := by omega
    have hmod : (i.val + r) % N = k.val := by
      rw [hsum, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt k.isLt
    exact hmod.symm

/-- Membership in a cyclic-window support is equivalently the cyclic offset from
the starting site being smaller than the window length, in the non-repeating regime
\(L ≤ N\). -/
theorem mem_cyclicWindowSupport_iff {N L : ℕ} (hLN : L ≤ N) (i k : Fin N) :
    k ∈ cyclicWindowSupport N L i ↔ ((k.val + N - i.val) % N < L) := by
  constructor
  · intro hk
    rw [cyclicWindowSupport, Finset.mem_image] at hk
    rcases hk with ⟨r, hrange, hr⟩
    have hrL : r < L := Finset.mem_range.mp hrange
    have hrN : r < N := Nat.lt_of_lt_of_le hrL hLN
    rw [← hr]
    change (((i.val + r) % N + N - i.val) % N) < L
    rw [offset_mod_eq i.isLt hrN]
    exact hrL
  · intro hk
    rw [cyclicWindowSupport, Finset.mem_image]
    let r := (k.val + N - i.val) % N
    refine ⟨r, Finset.mem_range.mpr hk, ?_⟩
    have hsite :=
      (eq_cyclic_site_of_offset_eq (Fin.pos i) (i := i) (k := k) (r := r) rfl).symm
    simpa [cyclicForwardSite, r] using hsite

@[simp]
theorem cyclicForwardSite_zero {N : ℕ} (i : Fin N) :
    cyclicForwardSite i 0 = i := by
  ext
  simp [cyclicForwardSite, Nat.mod_eq_of_lt i.isLt]

@[simp]
theorem cyclicForwardSite_forwardSite {N : ℕ} (i : Fin N) (a b : ℕ) :
    cyclicForwardSite (cyclicForwardSite i a) b = cyclicForwardSite i (a + b) := by
  ext
  simp only [cyclicForwardSite, Fin.val_mk]
  rw [Nat.mod_add_mod]
  congr 1
  omega

/-- The cyclic offset of the site \(i\), measured from its forward neighbour
`cyclicForwardSite i 1`, is \(N - 1\).

When a cyclic window of length \(L \le N\) is shifted one site forward, the
former starting site \(i\) wraps to cyclic offset \(N - 1\) relative to the new
start `cyclicForwardSite i 1`; equivalently, \(i\) lies exactly one
step behind the new start on the cycle. -/
theorem cyclicForwardSite_one_offset {N : ℕ} (i : Fin N) :
    (i.val + N - (cyclicForwardSite i 1).val) % N = N - 1 := by
  by_cases hi : i.val + 1 < N
  · have hval : (cyclicForwardSite i 1).val = i.val + 1 := by
      simp [cyclicForwardSite, Nat.mod_eq_of_lt hi]
    rw [hval]
    have hsub : i.val + N - (i.val + 1) = N - 1 := by omega
    rw [hsub]
    exact Nat.mod_eq_of_lt (by omega)
  · have hiN : i.val + 1 = N := by omega
    have hval : (cyclicForwardSite i 1).val = 0 := by
      simp [cyclicForwardSite, hiN]
    rw [hval]
    have hsub : i.val + N - 0 = (N - 1) + N := by omega
    rw [hsub, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

private theorem cyclicForwardSite_eq_mod_eq {N : ℕ} (i : Fin N) {a b : ℕ}
    (h : cyclicForwardSite i a = cyclicForwardSite i b) : a % N = b % N := by
  have hval := congrArg Fin.val h
  change (i.val + a) % N = (i.val + b) % N at hval
  have hmodEq : (i.val + a) ≡ (i.val + b) [MOD N] := by
    simpa [Nat.ModEq] using hval
  have hcancel : a ≡ b [MOD N] :=
    Nat.ModEq.add_left_cancel (Nat.ModEq.refl i.val) hmodEq
  simpa [Nat.ModEq] using hcancel

/-- Row-cardinality estimate for cyclic support overlap in the finite-overlap
regime used by the martingale proof.

If \(2L ≤ N\), then every length-\(L\) cyclic window can meet only the \(L - 1\)
clockwise starts and the \(L - 1\) counterclockwise starts.  Thus, after erasing
the window itself, at most \(2(L - 1)\) translated local terms overlap it. -/
theorem cyclicWindowsOverlap_card_le {N L : ℕ} (hLN : 2 * L ≤ N) (hL : 1 < L)
    (i : Fin N) :
    ((Finset.univ.erase i).filter (fun j => cyclicWindowsOverlap N L i j)).card ≤
      2 * (L - 1) := by
  classical
  let cw := cyclicWindowClockwiseNeighbours N L i
  let ccw := cyclicWindowCounterclockwiseNeighbours N L i
  have hLNle : L ≤ N := by omega
  have hsubset :
      (Finset.univ.erase i).filter (fun j => cyclicWindowsOverlap N L i j) ⊆
        cw ∪ ccw := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rcases hj with ⟨hjerase, hoverlap⟩
    have hji : j ≠ i := Finset.ne_of_mem_erase hjerase
    rcases hoverlap with ⟨k, hki, hkj⟩
    rw [cyclicWindowSupport, Finset.mem_image] at hki hkj
    rcases hki with ⟨a, haRange, hka⟩
    rcases hkj with ⟨b, hbRange, hkb⟩
    have haL : a < L := Finset.mem_range.mp haRange
    have hbL : b < L := Finset.mem_range.mp hbRange
    have haN : a < N := lt_of_lt_of_le haL hLNle
    have hbN : b < N := lt_of_lt_of_le hbL hLNle
    have hEq : cyclicForwardSite i a = cyclicForwardSite j b := hka.trans hkb.symm
    let x := (j.val + N - i.val) % N
    have hxN : x < N := by
      dsimp [x]
      exact Nat.mod_lt _ (Fin.pos i)
    have hjx : j = cyclicForwardSite i x := by
      simpa [x, cyclicForwardSite] using
        (eq_cyclic_site_of_offset_eq (Fin.pos i) (i := i) (k := j) (r := x) rfl)
    have hEq' : cyclicForwardSite i a = cyclicForwardSite i (x + b) := by
      simpa [hjx, cyclicForwardSite_forwardSite] using hEq
    have hmod := cyclicForwardSite_eq_mod_eq i hEq'
    have hxb_mod : (x + b) % N = a := by
      rw [Nat.mod_eq_of_lt haN] at hmod
      exact hmod.symm
    by_cases hxb_lt : x + b < N
    · -- No wraparound: the clockwise offset \(x\) is a positive distance below \(L\).
      have hsum : x + b = a := by
        rw [Nat.mod_eq_of_lt hxb_lt] at hxb_mod
        exact hxb_mod
      have hxpos : 0 < x := by
        by_contra hxzero
        push Not at hxzero
        have hx0 : x = 0 := by omega
        apply hji
        rw [hjx, hx0]
        simp
      have hxL : x < L := by omega
      have hrlt : x - 1 < L - 1 := by omega
      apply Finset.mem_union_left
      dsimp [cw, cyclicWindowClockwiseNeighbours]
      refine Finset.mem_image.mpr ⟨⟨x - 1, hrlt⟩, Finset.mem_univ _, ?_⟩
      have hstep : (⟨x - 1, hrlt⟩ : Fin (L - 1)).val + 1 = x := by
        simp
        omega
      simpa [hstep] using hjx.symm
    · -- Wraparound: the equivalent counterclockwise distance is \(b-a\), below \(L\).
      have hxb_ge : N ≤ x + b := Nat.le_of_not_gt hxb_lt
      have hxb_lt_two : x + b < 2 * N := by omega
      have hmod_sub : (x + b) % N = x + b - N := by
        rw [Nat.mod_eq_sub_mod hxb_ge]
        exact Nat.mod_eq_of_lt (by omega)
      have hsum : x + b - N = a := by
        rw [hmod_sub] at hxb_mod
        exact hxb_mod
      have hab : a < b := by omega
      have hdist_pos : 0 < b - a := by omega
      have hdist_lt : b - a < L := by omega
      have hdistN : b - a < N := lt_of_lt_of_le hdist_lt hLNle
      have hx_eq : x = N + a - b := by omega
      have hjback : j = cyclicBackwardSite i (b - a) := by
        rw [hjx]
        ext
        simp only [cyclicForwardSite, cyclicBackwardSite, Fin.val_mk]
        rw [Nat.mod_eq_of_lt hdistN, hx_eq]
        congr 1
        omega
      have hrlt : b - a - 1 < L - 1 := by omega
      apply Finset.mem_union_right
      dsimp [ccw, cyclicWindowCounterclockwiseNeighbours]
      refine Finset.mem_image.mpr ⟨⟨b - a - 1, hrlt⟩, Finset.mem_univ _, ?_⟩
      have hstep : (⟨b - a - 1, hrlt⟩ : Fin (L - 1)).val + 1 = b - a := by
        simp
        omega
      simpa [hstep] using hjback.symm
  have hcw_card : cw.card ≤ L - 1 := by
    dsimp [cw, cyclicWindowClockwiseNeighbours]
    simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin (L - 1))))
      (f := fun r : Fin (L - 1) => cyclicForwardSite i (r.val + 1)))
  have hccw_card : ccw.card ≤ L - 1 := by
    dsimp [ccw, cyclicWindowCounterclockwiseNeighbours]
    simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin (L - 1))))
      (f := fun r : Fin (L - 1) => cyclicBackwardSite i (r.val + 1)))
  calc
    ((Finset.univ.erase i).filter (fun j => cyclicWindowsOverlap N L i j)).card ≤
        (cw ∪ ccw).card := Finset.card_le_card hsubset
    _ ≤ cw.card + ccw.card := Finset.card_union_le cw ccw
    _ ≤ (L - 1) + (L - 1) := Nat.add_le_add hcw_card hccw_card
    _ = 2 * (L - 1) := by omega

/-- Linear restriction to a cyclic window at position \(i\). -/
def cyclicRestrictₗ {α : Type*} {N : ℕ} (hN : 0 < N) (L : ℕ)
    (i : Fin N) (τ : Fin N → α) : NSiteSpace α N →ₗ[ℂ] NSiteSpace α L where
  toFun ψ σ := ψ (cyclicCfg hN L i σ τ)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp]
theorem cyclicRestrictₗ_apply {α : Type*} {N : ℕ} (hN : 0 < N) (L : ℕ)
    (i : Fin N) (τ : Fin N → α) (ψ : NSiteSpace α N) (σ : Fin L → α) :
    cyclicRestrictₗ hN L i τ ψ σ = ψ (cyclicCfg hN L i σ τ) := rfl

omit [DecidableEq α] [Fintype α] in
/-- A cyclic restriction depends on the outside configuration only away from
the selected cyclic window. -/
theorem cyclicRestrictₗ_congr_outside {N L : ℕ} (hN : 0 < N) (i : Fin N)
    {τ₁ τ₂ : Fin N → α} (ψ : NSiteSpace α N)
    (hτ : ∀ k : Fin N, ¬((k.val + N - i.val) % N < L) → τ₁ k = τ₂ k) :
    cyclicRestrictₗ hN L i τ₁ ψ = cyclicRestrictₗ hN L i τ₂ ψ := by
  ext σ
  simp only [cyclicRestrictₗ_apply]
  congr 1
  ext k
  simp only [cyclicCfg]
  by_cases hwin : (k.val + N - i.val) % N < L
  · rw [dite_eq_left hwin, dite_eq_left hwin]
  · rw [dite_eq_right hwin, dite_eq_right hwin, hτ k hwin]

omit [DecidableEq α] [Fintype α] in
/-- Filling the selected cyclic interval in the outside configuration does not
change the corresponding cyclic restriction. -/
theorem cyclicRestrictₗ_cyclicCfg_outside [Finite α] {N L : ℕ} (hN : 0 < N)
    (i : Fin N) (ω : Fin L → α) (τ : Fin N → α)
    (ψ : NSiteSpace α N) :
    cyclicRestrictₗ hN L i (cyclicCfg hN L i ω τ) ψ =
      cyclicRestrictₗ hN L i τ ψ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  apply cyclicRestrictₗ_congr_outside
  intro k hk
  simp [cyclicCfg, hk]

omit [DecidableEq α] [Fintype α] in
/-- Reading the assembled cyclic configuration along the selected interval
recovers the inserted word. -/
theorem cyclicCfg_cyclicForwardSite {N L : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    (i : Fin N) (ω : Fin L → α) (τ : Fin N → α) :
    (fun r : Fin L => cyclicCfg hN L i ω τ (cyclicForwardSite i r.val)) = ω := by
  ext r
  simp only [cyclicCfg]
  have hrN : r.val < N := Nat.lt_of_lt_of_le r.isLt hLN
  have hoff :
      ((cyclicForwardSite i r.val).val + N - i.val) % N = r.val := by
    simpa [cyclicForwardSite] using offset_mod_eq i.isLt hrN
  have hidx :
      (⟨((cyclicForwardSite i r.val).val + N - i.val) % N,
        by rw [hoff]; exact r.isLt⟩ : Fin L) = r := by
    ext
    exact hoff
  rw [dite_eq_left (by rw [hoff]; exact r.isLt), hidx]

omit [DecidableEq α] [Fintype α] in
/-- Reading the assembled cyclic configuration at the site with cyclic offset
\(r\) recovers the inserted word at \(r\). -/
theorem cyclicCfg_cyclicForwardSite_apply [Finite α] {N L : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    (i : Fin N) (ω : Fin L → α) (τ : Fin N → α) (r : Fin L) :
    cyclicCfg hN L i ω τ (cyclicForwardSite i r.val) = ω r := by
  classical
  have : Fintype α := Fintype.ofFinite α
  exact congrFun (cyclicCfg_cyclicForwardSite hN hLN i ω τ) r

omit [DecidableEq α] [Fintype α] in
/-- Assembling the window extracted from a configuration around that same
configuration gives the configuration back. The assembled cyclic configuration
is the window replacement `replaceWindow` with its arguments reordered. -/
theorem cyclicCfg_extractWindow {N L : ℕ} (hN : 0 < N) (hLN : L ≤ N) (i : Fin N)
    (σ : Fin N → α) :
    cyclicCfg hN L i (extractWindow L i σ) σ = σ := by
  change replaceWindow L hLN i σ (extractWindow L i σ) = σ
  rw [replaceWindow_extractWindow]

omit [DecidableEq α] [Fintype α] in
/-- Updating an assembled cyclic configuration at the site with cyclic offset
\(r\) is the same as updating the inserted word at \(r\). -/
theorem update_cyclicCfg [Finite α] {N L : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    (i : Fin N) (ω : Fin L → α) (τ : Fin N → α) (r : Fin L) (x : α) :
    Function.update (cyclicCfg hN L i ω τ) (cyclicForwardSite i r.val) x =
      cyclicCfg hN L i (Function.update ω r x) τ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  ext k
  by_cases hk : k = cyclicForwardSite i r.val
  · subst hk
    rw [Function.update_self, cyclicCfg_cyclicForwardSite_apply hN hLN, Function.update_self]
  · rw [Function.update_of_ne hk]
    simp only [cyclicCfg]
    by_cases hoff : (k.val + N - i.val) % N < L
    · rw [dite_eq_left hoff, dite_eq_left hoff]
      have hne : (⟨(k.val + N - i.val) % N, hoff⟩ : Fin L) ≠ r := by
        intro hr
        apply hk
        exact eq_cyclic_site_of_offset_eq (N := N) hN (i := i) (k := k) (congrArg Fin.val hr)
      rw [Function.update_of_ne hne]
    · rw [dite_eq_right hoff, dite_eq_right hoff]

omit [DecidableEq α] [Fintype α] in
/-- Restricting the final site of a cyclic \((L + 1)\)-window peels off the site with
cyclic offset \(L\) and stores its value in the outside configuration. -/
theorem cyclicRestrictₗ_restrictLast {N L : ℕ} (hN : 0 < N)
    (i : Fin N) (τ : Fin N → α) (ψ : NSiteSpace α N) (j : α) :
    restrictLast (cyclicRestrictₗ hN (L + 1) i τ ψ) j =
      cyclicRestrictₗ hN L i
        (fun k => if (k.val + N - i.val) % N = L then j else τ k) ψ := by
  ext σ
  simp only [restrictLast_apply, cyclicRestrictₗ_apply]
  congr 1
  ext k
  simp only [cyclicCfg]
  by_cases hsmall : (k.val + N - i.val) % N < L
  · rw [dite_eq_left (Nat.lt_trans hsmall (Nat.lt_succ_self L)), dite_eq_left hsmall]
    simp [Fin.snoc, hsmall]
  · rw [dite_eq_right hsmall]
    by_cases hlast : (k.val + N - i.val) % N = L
    · rw [dite_eq_left (by omega : (k.val + N - i.val) % N < L + 1)]
      simp [Fin.snoc, hlast]
    · rw [dite_eq_right (by omega : ¬((k.val + N - i.val) % N < L + 1))]
      simp [hlast]

omit [DecidableEq α] [Fintype α] in
/-- Restricting the first site of a non-repeating cyclic \((L + 1)\)-window peels
off the site with cyclic offset `0`, stores its value in the outside
configuration, and moves the window start one site forward. -/
theorem cyclicRestrictₗ_restrictFirst {N L : ℕ} (hN : 0 < N) (hLN : L + 1 ≤ N)
    (i : Fin N) (τ : Fin N → α) (ψ : NSiteSpace α N) (j : α) :
    restrictFirst (cyclicRestrictₗ hN (L + 1) i τ ψ) j =
      cyclicRestrictₗ hN L (cyclicForwardSite i 1)
        (fun k => if (k.val + N - i.val) % N = 0 then j else τ k) ψ := by
  ext σ
  simp only [restrictFirst_apply, cyclicRestrictₗ_apply]
  congr 1
  ext k
  simp only [cyclicCfg]
  by_cases hzero : (k.val + N - i.val) % N = 0
  · have hk : k = i := by
      have hk' := eq_cyclic_site_of_offset_eq (N := N) hN (i := i) (k := k) hzero
      simpa [Nat.mod_eq_of_lt i.isLt] using hk'
    subst k
    have hshift_eq : (i.val + N - (cyclicForwardSite i 1).val) % N = N - 1 :=
      cyclicForwardSite_one_offset i
    have hshift : ¬((i.val + N - (cyclicForwardSite i 1).val) % N < L) := by
      rw [hshift_eq]
      omega
    rw [dite_eq_left (by omega : (i.val + N - i.val) % N < L + 1), dite_eq_right hshift]
    simp
  · let r := (k.val + N - i.val) % N
    have hrpos : 0 < r := Nat.pos_of_ne_zero hzero
    have hrN : r < N := Nat.mod_lt _ hN
    have hk_site : k = cyclicForwardSite i r := by
      have hsite :=
        eq_cyclic_site_of_offset_eq (N := N) hN (i := i) (k := k) (r := r) rfl
      simpa [cyclicForwardSite, r] using hsite
    have hshift_site : k = cyclicForwardSite (cyclicForwardSite i 1) (r - 1) := by
      rw [hk_site, cyclicForwardSite_forwardSite]
      congr 1
      omega
    have hshift_eq : (k.val + N - (cyclicForwardSite i 1).val) % N = r - 1 := by
      rw [hshift_site]
      change (((cyclicForwardSite i 1).val + (r - 1)) % N + N -
          (cyclicForwardSite i 1).val) % N = r - 1
      exact offset_mod_eq (cyclicForwardSite i 1).isLt (by omega : r - 1 < N)
    by_cases hsmall : (k.val + N - i.val) % N < L + 1
    · have hshiftSmall : (k.val + N - (cyclicForwardSite i 1).val) % N < L := by
        rw [hshift_eq]
        omega
      rw [dite_eq_left hsmall, dite_eq_left hshiftSmall]
      have hidx :
          (⟨(k.val + N - i.val) % N, hsmall⟩ : Fin (L + 1)) =
            Fin.succ
              (⟨(k.val + N - (cyclicForwardSite i 1).val) % N, hshiftSmall⟩ :
                Fin L) := by
        ext
        simp [hshift_eq, r]
        omega
      rw [hidx, Fin.cons_succ]
    · have hshiftLarge : ¬((k.val + N - (cyclicForwardSite i 1).val) % N < L) := by
        rw [hshift_eq]
        omega
      rw [dite_eq_right hsmall, dite_eq_right hshiftLarge]
      simp [hzero]

omit [DecidableEq α] [Fintype α] in
/-- For a non-wrapping window (\(i + L ≤ N\)), the cyclic config agrees with
the contiguous config. -/
theorem cyclicCfg_eq_contiguousCfg {N : ℕ} (hN : 0 < N) {L : ℕ} (hLN : L ≤ N)
    {i : Fin N} (hi : i.val + L ≤ N)
    (σ : Fin L → α) (τ : Fin N → α) :
    cyclicCfg hN L i σ τ = contiguousCfg i.val L σ τ := by
  ext ⟨k, hk⟩
  simp only [cyclicCfg, contiguousCfg]
  -- Compute the offset
  by_cases h : i.val ≤ k ∧ k < i.val + L
  · -- k is in the non-wrapping window
    have hoff : (k + N - i.val) % N = k - i.val := by
      have : k + N - i.val = k - i.val + N := by omega
      rw [this, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    have hlt : (k + N - i.val) % N < L := by omega
    rw [dite_eq_left hlt, dite_eq_left h]
    congr 1; ext; simp [hoff]
  · -- k is outside
    have hh : ¬(i.val ≤ k ∧ k < i.val + L) := h
    have hoff_ge : ¬((k + N - i.val) % N < L) := by
      intro habs
      apply hh
      constructor
      · by_contra hlt
        push Not at hlt
        -- k < i, so (k + N - i) % N = k + N - i ≥ N - i ≥ L
        have : k + N - i.val < N := by omega
        rw [Nat.mod_eq_of_lt this] at habs
        omega
      · by_contra hge
        push Not at hge
        -- i ≤ k (since ¬(k < i) would be handled above)
        -- and k ≥ i + L
        have hile : i.val ≤ k := by
          by_contra hlt
          push Not at hlt
          have : k + N - i.val < N := by omega
          rw [Nat.mod_eq_of_lt this] at habs
          omega
        have : (k + N - i.val) % N = k - i.val := by
          have : k + N - i.val = k - i.val + N := by omega
          rw [this, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        omega
    rw [dite_eq_right hoff_ge, dite_eq_right hh]

omit [DecidableEq α] [Fintype α] in
/-- The non-wrapping window condition from the cyclic definition implies
the contiguous window condition. -/
theorem cyclicRestrictₗ_eq_contiguousRestrictₗ [Finite α] {N : ℕ} (hN : 0 < N)
    {L : ℕ} (hLN : L ≤ N) {i : Fin N} (hi : i.val + L ≤ N)
    (τ : Fin N → α) (ψ : NSiteSpace α N) :
    cyclicRestrictₗ hN L i τ ψ = contiguousRestrictₗ i.val L (by omega) τ ψ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  ext σ
  simp [cyclicCfg_eq_contiguousCfg hN hLN hi]

end MPSTensor

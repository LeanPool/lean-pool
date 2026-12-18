/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Prism
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.TrackCover

/-!
# A primitive on a refinement of a cover of a contractible space

Choose dyadic tracks independently around each point. A pair of
tracks defines a weight at the finer of its two levels. For the
coboundary formula refine all three pairs to one common level.
No compactness of the ambient space is used.
-/
@[expose] public section

open Set Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Mesh
variable {X J : Type*}

private def scale (n m : ℕ) (p : ℕ → J) (k : ℕ) := p (k / 2^(m-n))

private theorem scale_more (p : ℕ → J) {n m l : ℕ} (a : n ≤ m) (b : m ≤ l) :
    scale m l (scale n m p) = scale n l p := by
  funext k
  unfold scale
  rw [Nat.div_div_eq_div_mul,← pow_add,show l - m + (m - n) = l - n by omega]

private theorem scale_last (p : ℕ → J) {n m : ℕ} (a : n ≤ m) :
    scale n m p (2^m - 1) = p (2^n - 1) := by
  induction m,a using Nat.le_induction with
  | base => simp [scale]
  | succ m hm ih =>
    rw [← scale_more p hm m.le_succ,pow_succ]
    have eq : (2^m * 2 - 1) / 2 = 2^m - 1 := by omega
    simpa only [scale,show m.succ-m=1 by omega,pow_one,eq] using ih

variable {U : J → Set X} {c : J → J → J → ℤ}

private def compare (c : J → J → J → ℤ) (o : J) (n m : ℕ) (p q : ℕ → J) :=
  scan c (scale n (max n m) p) (scale m (max n m) q) o (2^(max n m))

private theorem compare_eq (h : Cocycle U c) (o : J) {n m l : ℕ} (p q : ℕ → J)
    (a : n ≤ l) (b : m ≤ l) :
    compare c o n m p q = scan c (scale n l p) (scale m l q) o (2^l) := by
  have t := max_le a b
  rw [compare,← h.refine _ _ _ t]
  change scan c (scale (max n m) l (scale _ _ p)) (scale (max n m) l (scale _ _ q)) _ _ = _
  rw [scale_more _ (le_max_left _ _) t,scale_more _ (le_max_right _ _) t]

variable [TopologicalSpace X]

theorem Cocycle.refined [ContractibleSpace X] (h : Cocycle U c)
    (op : ∀ i, IsOpen (U i)) (cov : ∀ x, ∃ i, x ∈ U i) :
    ∃ (V : X → Set X) (φ : X → J) (d : X → X → ℤ), (∀ a, IsOpen (V a)) ∧
      (∀ x, ∃ a, x ∈ V a) ∧ (∀ a, V a ⊆ U (φ a)) ∧
      ∀ a b r x, x ∈ V a → x ∈ V b → x ∈ V r →
        d b r - d a r + d a b = c (φ a) (φ b) (φ r) := by
  obtain ⟨z,hz⟩ := id_nullhomotopic X
  obtain ⟨H⟩ := hz.symm
  obtain ⟨o,ho⟩ := cov z
  choose V n p vo vx track using trackCover U op cov H.toContinuousMap
  let φ (a : X) := p a (2^(n a)-1)
  let d (a b : X) := compare c o (n a) (n b) (p a) (p b)
  refine ⟨V,φ,d,vo,fun x => ⟨x,vx x⟩,?_,?_⟩
  · intro a x hx
    have pos : 0 < 2 ^ n a := by positivity
    have th := track a (2^n a-1) (by omega) 1
    rw [show ((1 : I) : ℝ) = 1 from rfl,one_mul,Nat.cast_sub
      pos,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at th
    have he : H (1,x) ∈ U (φ a) := th (by linarith) (by linarith) x hx
    rw [H.apply_one] at he
    exact he
  intro a b r x ha hb hr
  let m := max (max (n a) (n b)) (n r)
  have la : n a ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have lb : n b ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have lr : n r ≤ m := le_max_right _ _
  let P (u : X) := scale (n u) m (p u)
  have pos : 0 < (2 : ℝ)^m := by positivity
  have step (k : ℕ) (hk : k < 2^m) :
      ∃ y, y ∈ U (if k = 0 then o else P a (k-1)) ∧
        y ∈ U (if k = 0 then o else P b (k-1)) ∧ y ∈ U (if k = 0 then o else P r (k-1)) ∧
        y ∈ U (P a k) ∧ y ∈ U (P b k) ∧ y ∈ U (P r k) := by
    let t : I := ⟨(k : ℝ) / 2^m,by positivity,by
      rw [div_le_iff₀ pos,one_mul]
      exact_mod_cast hk.le⟩
    have time : (t : ℝ) * 2^m = k := div_mul_cancel₀ _ pos.ne'
    have pair (u : X) (hu : x ∈ V u) (l : n u ≤ m) :
        H (t,x) ∈ U (if k = 0 then o else P u (k-1)) ∧ H (t,x) ∈ U (P u k) := by
      have ht := trackCover_refine U H.toContinuousMap (track u) l
      refine ⟨?_,ht k hk t time.ge (by linarith) x hu⟩
      split
      · rename_i h0
        have eq : t = 0 := Subtype.ext (by simp [t,h0])
        rw [eq,H.apply_zero]
        exact ho
      · rename_i h0
        have eq : ((k-1 : ℕ) : ℝ) = k - (1 : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
        exact ht (k-1) (by omega) t (by linarith) (by linarith) x hu
    exact ⟨H (t,x),(pair a ha la).1,(pair b hb lb).1,(pair r hr lr).1,
      (pair a ha la).2,(pair b hb lb).2,(pair r hr lr).2⟩
  have result := h.telescope (P a) (P b) (P r) o (2^m) step
  unfold d
  rw [compare_eq h _ _ _ lb lr,compare_eq h _ _ _ la lr,compare_eq h _ _ _ la lb]
  simpa only [P,ite_eq_right (by positivity : 2^m ≠ (0 : ℕ)),scale_last _ la,scale_last _ lb,
    scale_last _ lr,φ] using result

end WhiteheadDirect.Mesh

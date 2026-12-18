/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.Pinch

/-!
# Outer-word equality for the cap operation

Removing adjacent inverse letters appends the coefficient following the
second letter to the preceding corner. The preceding corner can be the
marker. We use its zero sign to include it in the same list calculation.
-/

@[expose] public section

namespace IdentitySystem.Pinch
open Monoid

variable {G D : Type*} [Group G] {m : ℕ}

theorem eval_congr (col col' : D → Fin m) (s s' : D → ℤ) (c c' : D → G)
    (l : List D) (hcol : ∀ z ∈ l, col' z = col z)
    (hs : ∀ z ∈ l, s' z = s z) (hc : ∀ z ∈ l, c' z = c z) :
    eval col' s' c' l = eval col s c l := by
  unfold eval
  apply congrArg List.prod
  apply List.map_congr_left
  intro z hz
  simp only [hcol z hz,hs z hz,hc z hz]

theorem eval_append (col : D → Fin m) (s : D → ℤ) (c : D → G) (l r : List D) :
    eval col s c (l ++ r) = eval col s c l * eval col s c r := by
  simp only [eval,List.map_append,List.prod_append]

theorem eval_cancel_pair (col : D → Fin m) (s : D → ℤ) (c : D → G)
    (x y : D) (post : List D)
    (hcol : col x = col y) (hc : c x = 1) (hs : s y = -s x) :
    eval col s c (x :: y :: post) = Coprod.inl (c y) * eval col s c post := by
  rw [eval_cons,eval_cons,hcol,hc,hs,map_one,mul_one,zpow_neg]
  simp only [mul_assoc,mul_inv_cancel_left]

/-- At the predecessor d, merge the trailing coefficient of y into c d. -/
theorem cap_at [DecidableEq D] (σ : Equiv.Perm D) (col : D → Fin m)
    (s s' : D → ℤ) (c c' : D → G) (pre post : List D) (d x y : D)
    (hn : (pre ++ d :: x :: y :: post).Nodup) (hd : σ d = x)
    (hcol : col x = col y) (hc : c x = 1) (hs : s y = -s x)
    (hs' : ∀ z ∈ pre ++ d :: post, s' z = s z)
    (hc' : ∀ z ∈ pre ++ d :: post, c' z = if σ z = x then c z * c y else c z) :
    eval col s' c' (pre ++ d :: post) = eval col s c (pre ++ d :: x :: y :: post) := by
  obtain ⟨_,hn',hsep⟩ := List.nodup_append.mp hn
  have hdpre : d ∉ pre := fun h => hsep d h d (by simp) rfl
  have hdpost : d ∉ post := fun h => (List.nodup_cons.mp hn').1 (by simp [h])
  have unchanged (l : List D) (hmem : ∀ z ∈ l, z ∈ pre ++ d :: post) (hnot : d ∉ l) :
      eval col s' c' l = eval col s c l := by
    refine eval_congr col col s s' c c' l (fun _ _ => rfl) (fun z hz => hs' z (hmem z hz)) ?_
    intro z hz
    have hne : σ z ≠ x := fun he => hnot ((σ.injective (he.trans hd.symm)) ▸ hz)
    rw [hc' z (hmem z hz),ite_eq_right hne]
  rw [eval_append,eval_append,unchanged pre (by intro z hz; simp [hz]) hdpre,
    eval_cons,eval_cons,unchanged post (by intro z hz; simp [hz]) hdpost,
    eval_cancel_pair col s c x y post hcol hc hs,hs' d (by simp),hc' d (by simp),
    ite_eq_left hd,map_mul]
  simp only [mul_assoc]

/-- The outer marker need not be distinct from the predecessor of x. -/
theorem cap_value [DecidableEq D] (σ : Equiv.Perm D) (col : D → Fin m)
    (s s' : D → ℤ) (c c' : D → G) (o : D) (pre post : List D) (x y : D)
    (hn : (o :: (pre ++ x :: y :: post)).Nodup)
    (hchain : (o :: ((pre ++ x :: y :: post) ++ [o])).IsChain (fun d e => σ d = e))
    (ho : s o = 0) (hcol : col x = col y) (hc : c x = 1) (hs : s y = -s x)
    (hs' : ∀ z ∈ o :: (pre ++ post), s' z = s z)
    (hc' : ∀ z ∈ o :: (pre ++ post), c' z = if σ z = x then c z * c y else c z) :
    Coprod.inl (c' o) * eval col s' c' (pre ++ post) =
      Coprod.inl (c o) * eval col s c (pre ++ x :: y :: post) := by
  let d := (o :: pre).getLast (List.cons_ne_nil _ _)
  let prefixList := (o :: pre).dropLast
  have hprefix : prefixList ++ [d] = o :: pre := List.dropLast_concat_getLast _
  have rejoin (l : List D) : prefixList ++ d :: l = o :: (pre ++ l) := by
    calc
      _ = (prefixList ++ [d]) ++ l := by simp
      _ = _ := by rw [hprefix]; rfl
  have hadj : (prefixList ++ d :: x :: y :: (post ++ [o])).IsChain (fun a b => σ a = b) := by
    rw [rejoin]
    simpa only [List.append_assoc,List.cons_append] using hchain
  have hd : σ d = x := (List.isChain_append_cons_cons.mp hadj).2.1
  have h := cap_at σ col s s' c c' prefixList post d x y
    (by rw [rejoin]; exact hn) hd hcol hc hs
    (by rw [rejoin]; exact hs') (by rw [rejoin]; exact hc')
  rw [rejoin,rejoin,eval_cons,eval_cons,hs' o List.mem_cons_self,ho,zpow_zero,one_mul] at h
  exact h

end IdentitySystem.Pinch

/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Mesh

/-!
# The prism formula for a two-cocycle

Each track consists of consecutive chart labels. A change of charts
at a subdivision point gives two signed triangles. Duplicating every
label inserts only degenerate triangles, so tracks of different dyadic
depths can be compared on any common refinement.
-/
@[expose] public section

open Set Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Mesh
variable {X J : Type*}

/-- Integral overlap data satisfying the cocycle relations used for prisms of open sets. -/
structure Cocycle (U : J → Set X) (c : J → J → J → ℤ) : Prop where
  left : ∀ i j k, c j i k = -c i j k
  right : ∀ i j k, c i k j = -c i j k
  law : ∀ i j k l x, x ∈ U i → x ∈ U j → x ∈ U k → x ∈ U l →
    c j k l - c i k l + c i j l - c i j k = 0

/-- The cocycle contribution of the two triangles in one segment of the prism. -/
def strip (c : J → J → J → ℤ) (p q a b : J) := c p a b - c p q b

/-- Sum the cocycle contributions along a sequence of overlap indices. -/
def scan (c : J → J → J → ℤ) (P Q : ℕ → J) (o : J) (n : ℕ) :=
  ∑ k ∈ Finset.range n,
    strip c (if k = 0 then o else P (k-1)) (if k = 0 then o else Q (k-1)) (P k) (Q k)

namespace Cocycle
variable {U : J → Set X} {c : J → J → J → ℤ} (h : Cocycle U c)
include h

theorem dup (i j : J) : c i i j = 0 ∧ c i j j = 0 := by
  have := h.left i i j
  have := h.right i j j
  omega

theorem change {p q r a b d : J} {x : X} (hp : x ∈ U p) (hq : x ∈ U q)
    (hr : x ∈ U r) (ha : x ∈ U a) (hb : x ∈ U b) (hd : x ∈ U d) :
    strip c q r b d - strip c p r a d + strip c p q a b = c a b d - c p q r := by
  unfold strip
  linarith [h.law _ _ _ _ _ hp hq hb hd,h.law _ _ _ _ _ hp hq hr hd,
    h.law _ _ _ _ _ hp ha hb hd]

theorem double (P Q : ℕ → J) (o : J) (n : ℕ) :
    scan c (fun k => P (k / 2)) (fun k => Q (k / 2)) o (n * 2) = scan c P Q o n := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    unfold scan at ih ⊢
    rw [Nat.succ_mul,Finset.sum_range_succ,Finset.sum_range_succ,ih]
    conv => rhs; rw [Finset.sum_range_succ]
    have a : (n * 2 + 1) / 2 = n := by omega
    have b : (n * 2 - 1) / 2 = n - 1 := by omega
    simp only [Nat.add_sub_cancel,a,b,Nat.mul_div_cancel _ (by decide : 0 < 2),
      Nat.succ_ne_zero,ite_false,mul_eq_zero,OfNat.ofNat_ne_zero,or_false,strip,
      (h.dup _ _).1,(h.dup _ _).2,sub_zero,add_zero]

theorem refine (P Q : ℕ → J) (o : J) {m n : ℕ} (le : n ≤ m) :
    scan c (fun k => P (k / 2^(m-n))) (fun k => Q (k / 2^(m-n))) o (2^m) =
      scan c P Q o (2^n) := by
  induction m,le using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [pow_succ 2 m, Nat.succ_sub hm,pow_succ']
    simp only [← Nat.div_div_eq_div_mul]
    exact (h.double (fun k => P (k / 2^(m-n))) (fun k => Q (k / 2^(m-n))) o (2^m)).trans ih

theorem telescope (P Q R : ℕ → J) (o : J) (n : ℕ)
    (inside : ∀ k, k < n → ∃ x,
      x ∈ U (if k = 0 then o else P (k - 1)) ∧ x ∈ U (if k = 0 then o else Q (k - 1)) ∧
      x ∈ U (if k = 0 then o else R (k - 1)) ∧ x ∈ U (P k) ∧ x ∈ U (Q k) ∧ x ∈ U (R k)) :
    scan c Q R o n - scan c P R o n + scan c P Q o n =
      c (if n = 0 then o else P (n-1)) (if n = 0 then o else Q (n-1))
        (if n = 0 then o else R (n-1)) := by
  induction n with
  | zero => simp [scan,(h.dup _ _).1]
  | succ n ih =>
    obtain ⟨x,hp,hq,hr,ha,hb,hd⟩ := inside n n.lt_succ_self
    have he := h.change hp hq hr ha hb hd
    specialize ih (fun k hk => inside k (Nat.lt_succ_of_lt hk))
    simp only [scan,Finset.sum_range_succ,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at ih ⊢
    linarith

end Cocycle
end WhiteheadDirect.Mesh

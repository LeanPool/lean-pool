/-
Copyright (c) 2026 Yi Taifeng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Taifeng
-/

-- Modified for Lean Pool.

module

public import LeanPool.BolMoufangDistance.Moufang.Basic

/-!
# Hamming-distance inequalities for Moufang translations
-/

@[expose] public section

namespace MoufangDistance

variable {A : Type} [Fintype A] [DecidableEq A]

/-- A permutation of the inputs just relabels the mismatch set. -/
private theorem hamming_precomp (u v t : A → A) (ht : Function.Bijective t) :
    hammingDist (u ∘ t) (v ∘ t) = hammingDist u v := by
  unfold hammingDist
  apply Finset.card_bij (fun x _ => t x)
  · intro x hx
    simpa [Function.comp_def] using hx
  · intro x _ y _ h
    exact ht.1 h
  · intro y hy
    obtain ⟨x, rfl⟩ := ht.2 y
    exact ⟨x, by simpa [Function.comp_def] using hy, rfl⟩

private theorem hamming_comp_bound (u u' v v' : A → A) (hv : Function.Bijective v) :
    hammingDist (u ∘ v) (u' ∘ v') ≤ hammingDist u u' + hammingDist v v' := by
  calc
    _ ≤ hammingDist (u ∘ v) (u' ∘ v) + hammingDist (u' ∘ v) (u' ∘ v') :=
      hammingDist_triangle _ _ _
    _ ≤ _ := Nat.add_le_add (hamming_precomp _ _ _ hv).le
      (hammingDist_comp_le_hammingDist fun _ => u')

/-- Compare two translation identities of the form U ∘ S = B ∘ C ∘ T. -/
private theorem hamming_translation_word (u u' s s' b b' c c' t t' : A → A)
    (hs : Function.Bijective s) (hc : Function.Bijective c) (ht : Function.Bijective t)
    (hw : u ∘ s = b ∘ c ∘ t) (hw' : u' ∘ s' = b' ∘ c' ∘ t') :
    hammingDist u u' ≤
      hammingDist b b' + hammingDist c c' + hammingDist t t' + hammingDist s s' := by
  have h₁ := hamming_comp_bound b b' (c ∘ t) (c' ∘ t') (hc.comp ht)
  have h₂ := hamming_comp_bound c c' t t' ht
  have h₃ : hammingDist (u' ∘ s') (u' ∘ s) ≤ hammingDist s s' := by
    rw [hammingDist_comm s s']
    exact hammingDist_comp_le_hammingDist (fun _ => u')
  have h₄ := hammingDist_triangle (u ∘ s) (u' ∘ s') (u' ∘ s)
  rw [hamming_precomp _ _ _ hs, hw, hw'] at h₄
  rw [hw'] at h₃
  omega

variable {f g : A → A → A}

/-- The middle Moufang identity writes the left translation by a product as a word
in the translations by its factors. -/
theorem product_left (hf : IsMoufang f) (hg : IsMoufang g) (a b a' b' : A) :
    errL f g (f a b) (g a' b') ≤ errL f g a a' + 2 * errR f g a a' + errL f g b b' := by
  have h := hamming_translation_word
    (f (f a b)) (g (g a' b')) (fun z => f z a) (fun z => g z a')
    (fun z => f z a) (fun z => g z a') (f a) (g a') (f b) (g b')
    (hf.right_bij a) (hf.left_bij a) (hf.left_bij b)
    (funext (hf.moufang a b)) (funext (hg.moufang a' b'))
  unfold errL errR
  omega

/-- The same Moufang identity with its repeated variable in the second factor
controls the right translation by a product. -/
theorem product_right (hf : IsMoufang f) (hg : IsMoufang g) (a b a' b' : A) :
    errR f g (f a b) (g a' b') ≤ errR f g b b' + 2 * errL f g b b' + errR f g a a' := by
  have h := hamming_translation_word
    (fun z => f z (f a b)) (fun z => g z (g a' b')) (f b) (g b')
    (fun z => f z b) (fun z => g z b') (f b) (g b') (fun z => f z a) (fun z => g z a')
    (hf.left_bij b) (hf.left_bij b) (hf.right_bij a)
    (funext fun z => hf.moufang b z a) (funext fun z => hg.moufang b' z a')
  unfold errL errR
  omega

private theorem hamming_apart (u v : A → A) (h : ∀ i, u i ≠ v i) :
    hammingDist u v = Fintype.card A := by
  simp [hammingDist, h]

/-- Distinct target labels disagree in every position of both translations. -/
theorem separate_right (hg : IsMoufang g) (a : A) {b c : A} (h : b ≠ c) :
    2 * Fintype.card A ≤ cost f g a b + cost f g a c := by
  have hl := hammingDist_triangle_left (g b) (g c) (f a)
  have hr := hammingDist_triangle_left (fun x => g x b) (fun x => g x c) (fun x => f x a)
  rw [hamming_apart _ _ (fun i he => h ((hg.right_bij i).1 he))] at hl
  rw [hamming_apart _ _ (fun i he => h ((hg.left_bij i).1 he))] at hr
  unfold cost errL errR
  omega

/-- Distinct source labels disagree in every position of both translations. -/
theorem separate_left (hf : IsMoufang f) {a b : A} (c : A) (h : a ≠ b) :
    2 * Fintype.card A ≤ cost f g a c + cost f g b c := by
  have hl := hammingDist_triangle_right (f a) (f b) (g c)
  have hr := hammingDist_triangle_right (fun x => f x a) (fun x => f x b) (fun x => g x c)
  rw [hamming_apart _ _ (fun i he => h ((hf.right_bij i).1 he))] at hl
  rw [hamming_apart _ _ (fun i he => h ((hf.left_bij i).1 he))] at hr
  unfold cost errL errR
  omega

end MoufangDistance

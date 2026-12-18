/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Mesh

/-!
# Orienting the cochains of a cover

Alternating a function supported on increasing triples gives the original
coefficient on each ordered face. For group values we orient an edge by
inversion and transport the triangle equation across adjacent swaps.
-/

@[expose] public section

open Set
namespace WhiteheadDirect.Mesh

variable {X J : Type*} [LinearOrder J] (U : J → Set X)

theorem alternating (h : OrderThree U) (w : F U → ℤ) :
    ∃ c : J → J → J → ℤ,
      (∀ t : F U, c t.val.1 t.val.2.1 t.val.2.2 = w t) ∧
      (∀ i j k, c j i k = -c i j k) ∧ (∀ i j k, c i k j = -c i j k) ∧
      ∀ i j k l x, x ∈ U i → x ∈ U j → x ∈ U k → x ∈ U l →
        c j k l - c i k l + c i j l - c i j k = 0 := by
  classical
  let p (i j k : J) := if ht : i < j ∧ j < k ∧ (U i ∩ U j ∩ U k).Nonempty
    then w ⟨(i,j,k),ht⟩ else 0
  let c (i j k : J) := p i j k - p i k j + p j k i - p j i k + p k i j - p k j i
  have fst (i j k : J) : c j i k = -c i j k := by unfold c; abel
  have snd (i j k : J) : c i k j = -c i j k := by unfold c; abel
  refine ⟨c,?_,fst,snd,?_⟩
  · rintro ⟨⟨i,j,k⟩,ht⟩
    change i < j ∧ j < k ∧ (U i ∩ U j ∩ U k).Nonempty at ht
    simp [c,p,ht,ht.1.not_gt,ht.2.1.not_gt,(ht.1.trans ht.2.1).not_gt]
  · have d₁ (i j : J) : c i i j = 0 := by linarith [fst i i j]
    have d₂ (i j : J) : c i j j = 0 := by linarith [snd i j j]
    have d₃ (i j : J) : c i j i = 0 := by rw [snd i i j,d₁,neg_zero]
    intro i j k l x hi hj hk hl
    rcases h i j k l x hi hj hk hl with rfl|rfl|rfl|rfl|rfl|rfl
    · simp [d₁]
    · simp [d₁,d₃,fst i j l]
    · rw [d₃,d₃,snd j i k,fst i j k]
      abel
    · simp [d₁,d₂]
    · rw [d₃,d₂,snd i j k]
      abel
    · simp [d₂]

theorem orient {G : Type*} [Group G] (f : E U → G)
    (law : ∀ t, f (bc U t) * f (ab U t) = f (ac U t)) :
    ∃ g : J → J → G, (∀ e : E U, g (a U e) (b U e) = f e) ∧
      ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g j k * g i j = g i k := by
  classical
  let p (i j : J) := if he : i < j ∧ (U i ∩ U j).Nonempty then f ⟨(i,j),he⟩ else 1
  let g (i j : J) := (p j i)⁻¹ * p i j
  have agree (e : E U) : g (a U e) (b U e) = f e := by
    rcases e with ⟨⟨i,j⟩,he⟩
    change i < j ∧ (U i ∩ U j).Nonempty at he
    simp [g,p,a,b,he,he.1.not_gt]
  have rev (i j : J) : g j i = (g i j)⁻¹ := by simp [g]
  have swap₁ (i j k : J) (e : g j k * g i j = g i k) :
      g i k * g j i = g j k := by
    rw [← e,rev i j,mul_inv_cancel_right]
  have swap₂ (i j k : J) (e : g j k * g i j = g i k) :
      g k j * g i k = g i j := by
    rw [← e,rev j k,inv_mul_cancel_left]
  refine ⟨g,agree,?_⟩
  intro i j k x hi hj hk
  have sorted (u v w : J) (hu : x ∈ U u) (hv : x ∈ U v) (hw : x ∈ U w)
      (uv : u ≤ v) (vw : v ≤ w) : g v w * g u v = g u w := by
    rcases uv.eq_or_lt with rfl|e
    · simp [g]
    rcases vw.eq_or_lt with rfl|e'
    · simp [g]
    let t : F U := ⟨(u,v,w),e,e',x,⟨hu,hv⟩,hw⟩
    change g (a U (bc U t)) (b U (bc U t)) * g (a U (ab U t)) (b U (ab U t)) =
      g (a U (ac U t)) (b U (ac U t))
    rw [agree,agree,agree,law]
  rcases le_total i j with ij|ji
  · rcases le_total j k with jk|kj
    · exact sorted i j k hi hj hk ij jk
    rcases le_total i k with ik|ki
    · exact swap₂ _ _ _ (sorted i k j hi hk hj ik kj)
    · exact swap₂ _ _ _ (swap₁ _ _ _ (sorted k i j hk hi hj ki ij))
  · rcases le_total i k with ik|ki
    · exact swap₁ _ _ _ (sorted j i k hj hi hk ji ik)
    rcases le_total j k with jk|kj
    · exact swap₁ _ _ _ (swap₂ _ _ _ (sorted j k i hj hk hi jk ki))
    · exact swap₁ _ _ _ (swap₂ _ _ _ (swap₁ _ _ _ (sorted k j i hk hj hi kj ji)))

end WhiteheadDirect.Mesh

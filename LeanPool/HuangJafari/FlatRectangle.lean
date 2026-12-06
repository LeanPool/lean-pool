/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

-- Modified for Lean Pool.

module

public import LeanPool.HuangJafari.Factorization
public import LeanPool.HuangJafari.Scaling
import LeanPool.HuangJafari.CyclicFactorization
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Nonsingularity of flat Apéry rectangles -/

@[expose] public section

open scoped BigOperators NNRat

namespace HuangJafari

private def InDiff (S : AddSubmonoid ℕ) (z : ℤ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, (a : ℤ) - (b : ℤ) = z

private lemma inDiff_natCast {S : AddSubmonoid ℕ} {x : ℕ} (hx : x ∈ S) : InDiff S x :=
  ⟨x, hx, 0, S.zero_mem, by simp⟩

private lemma inDiff_add {S : AddSubmonoid ℕ} {x y : ℤ} (hx : InDiff S x) (hy : InDiff S y) :
    InDiff S (x + y) := by
  rcases hx with ⟨a₁, ha₁, b₁, hb₁, h₁⟩
  rcases hy with ⟨a₂, ha₂, b₂, hb₂, h₂⟩
  exact ⟨a₁ + a₂, S.add_mem ha₁ ha₂, b₁ + b₂, S.add_mem hb₁ hb₂, by push_cast; omega⟩

private lemma inDiff_zmul (c : ℤ) {S : AddSubmonoid ℕ} {x : ℤ} (hx : InDiff S x) :
    InDiff S (c * x) := by
  rcases hx with ⟨a, ha, b, hb, h⟩
  let p : ℕ := c.toNat
  let q : ℕ := (-c).toNat
  have hc : (p : ℤ) - (q : ℤ) = c := by omega
  refine ⟨p * a + q * b,
    S.add_mem (by simpa [nsmul_eq_mul] using S.nsmul_mem ha p)
      (by simpa [nsmul_eq_mul] using S.nsmul_mem hb q),
    p * b + q * a,
    S.add_mem (by simpa [nsmul_eq_mul] using S.nsmul_mem hb p)
      (by simpa [nsmul_eq_mul] using S.nsmul_mem ha q), ?_⟩
  calc
    ((p * a + q * b : ℕ) : ℤ) - ((p * b + q * a : ℕ) : ℤ)
        = ((p : ℤ) - (q : ℤ)) * ((a : ℤ) - (b : ℤ)) := by push_cast; ring
    _ = c * x := by rw [hc, h]

private lemma exists_list_gcd_diff (S : AddSubmonoid ℕ) :
    ∀ l : List ℕ, l ≠ [] → (∀ g ∈ l, 0 < g) → (∀ g ∈ l, g ∈ S) →
      ∃ d : ℕ, 0 < d ∧ (∀ g ∈ l, d ∣ g) ∧ InDiff S d
  | [], hne, _, _ => False.elim (hne rfl)
  | [g], _, hpos, hS =>
    ⟨g, hpos g (by simp), fun x hx ↦ by rw [List.mem_singleton.mp hx],
      inDiff_natCast (hS g (by simp))⟩
  | g :: b :: rest, _, hpos, hS => by
    have hpos' : ∀ x ∈ b :: rest, 0 < x := fun x hx ↦ hpos x (List.mem_cons_of_mem g hx)
    have hS' : ∀ x ∈ b :: rest, x ∈ S := fun x hx ↦ hS x (List.mem_cons_of_mem g hx)
    rcases exists_list_gcd_diff S (b :: rest) (List.cons_ne_nil b rest) hpos' hS' with
      ⟨m, hm_pos, hm_dvd, hm_diff⟩
    let d : ℕ := Nat.gcd g m
    refine ⟨d, Nat.gcd_pos_of_pos_right g hm_pos, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.gcd_dvd_left x m
      · exact dvd_trans (Nat.gcd_dvd_right g m) (hm_dvd x hx')
    · have hg_diff : InDiff S g := inDiff_natCast (hS g (by simp))
      have hbez : (d : ℤ) = Nat.gcdA g m * (g : ℤ) + Nat.gcdB g m * (m : ℤ) := by
        have h1 := Nat.gcd_eq_gcd_ab g m
        dsimp [d]
        linarith
      rw [hbez]
      exact inDiff_add (inDiff_zmul _ hg_diff) (inDiff_zmul _ hm_diff)

private lemma exists_gcd_diff {S : AddSubmonoid ℕ} (hS : IsNumericalSemigroup S) :
    ∃ d : ℕ, 0 < d ∧ (∀ s ∈ S, d ∣ s) ∧ InDiff S d := by
  rcases hS with ⟨G, hGne, hGpos, hGcl⟩
  have hne : G.toList ≠ [] := by
    intro h
    rcases hGne with ⟨x, hx⟩
    have hxL : x ∈ G.toList := Finset.mem_toList.mpr hx
    rw [h] at hxL
    simp at hxL
  have hLpos : ∀ g ∈ G.toList, 0 < g := fun g hg ↦ hGpos g (Finset.mem_toList.mp hg)
  have hLS : ∀ g ∈ G.toList, g ∈ S :=
    fun g hg ↦ hGcl ▸ AddSubmonoid.subset_closure (Finset.mem_toList.mp hg)
  rcases exists_list_gcd_diff S G.toList hne hLpos hLS with ⟨d, hd_pos, hd_L, hd_diff⟩
  let D : AddSubmonoid ℕ :=
    { carrier := { x : ℕ | d ∣ x }
      zero_mem' := dvd_zero d
      add_mem' := fun ha hb ↦ dvd_add ha hb }
  have hle : S ≤ D := by
    rw [← hGcl]
    exact AddSubmonoid.closure_le.mpr fun g hg ↦ hd_L g (Finset.mem_toList.mpr hg)
  exact ⟨d, hd_pos, fun s hs ↦ hle hs, hd_diff⟩

private lemma apery_mod_inj {S S' : AddSubmonoid ℕ} {d : ℕ}
    (hflat : IsFlatAlg S S') (hd_diff : InDiff S d)
    {w₁ w₂ : ℕ} (hw₁ : IsApery S S' w₁) (hw₂ : IsApery S S' w₂)
    (hmod : (w₁ : ZMod d) = (w₂ : ZMod d)) : w₁ = w₂ := by
  have hmodZ : ((w₁ : ℤ) : ZMod d) = ((w₂ : ℤ) : ZMod d) := by exact_mod_cast hmod
  rcases (ZMod.intCast_eq_intCast_iff_dvd_sub (w₁ : ℤ) (w₂ : ℤ) d).mp hmodZ with ⟨k, hk⟩
  have hk_diff : InDiff S ((w₂ : ℤ) - (w₁ : ℤ)) := by
    rw [hk, mul_comm]
    exact inDiff_zmul k hd_diff
  rcases hk_diff with ⟨s₁, hs₁, s₂, hs₂, hs_sub⟩
  have h_eq : s₁ + w₁ = s₂ + w₂ := by omega
  have hx : s₁ + w₁ ∈ S' := S'.add_mem (hflat.1 hs₁) hw₁.1
  rcases hflat.2 (s₁ + w₁) hx with ⟨p, _, hp_uniq⟩
  have hp1 : (s₁, w₁) = p := hp_uniq (s₁, w₁) ⟨hs₁, hw₁, rfl⟩
  have hp2 : (s₂, w₂) = p := hp_uniq (s₂, w₂) ⟨hs₂, hw₂, h_eq.symm⟩
  exact Prod.mk.inj (hp1.trans hp2.symm) |>.2

private lemma apery_mod_surj {S S' : AddSubmonoid ℕ} {d : ℕ} [NeZero d]
    (hd_pos : 0 < d) (hd_dvd : ∀ s ∈ S, d ∣ s) (h1_diff : InDiff S' 1)
    (z : ZMod d) : ∃ w : ℕ, IsApery S S' w ∧ (w : ZMod d) = z := by
  classical
  have hz_diff : InDiff S' (z.val : ℤ) := by
    simpa using inDiff_zmul (z.val : ℤ) h1_diff
  rcases hz_diff with ⟨a, ha, b, hb, hab⟩
  have ha_eq : a = z.val + b := by omega
  let m : ℕ := a + (d - 1) * b
  have hm_S' : m ∈ S' :=
    S'.add_mem ha (by simpa [nsmul_eq_mul] using S'.nsmul_mem hb (d - 1))
  have hm_eq : m = z.val + d * b := by
    have hd1 : 1 + (d - 1) = d := by omega
    calc
      m = z.val + (1 * b + (d - 1) * b) := by simp [m, ha_eq, add_assoc]
      _ = z.val + (1 + (d - 1)) * b := by rw [← add_mul]
      _ = z.val + d * b := by rw [hd1]
  have hm_mod : (m : ZMod d) = z := by
    rw [hm_eq]
    push_cast
    simp
  have hex : ∃ k : ℕ, k ∈ S' ∧ (k : ZMod d) = z := ⟨m, hm_S', hm_mod⟩
  let w : ℕ := Nat.find hex
  have hw_S' : w ∈ S' := (Nat.find_spec hex).1
  have hw_mod : (w : ZMod d) = z := (Nat.find_spec hex).2
  refine ⟨w, ⟨hw_S', fun s₁ hs₁ s₂ hs₂ hsum ↦ ?_⟩, hw_mod⟩
  by_contra hs₁_ne
  have hs₂_lt : s₂ < w := by omega
  have hs₁_zero_mod : (s₁ : ZMod d) = 0 :=
    (ZMod.natCast_eq_zero_iff s₁ d).mpr (hd_dvd s₁ hs₁)
  have hs₂_mod : (s₂ : ZMod d) = z := by
    calc
      (s₂ : ZMod d) = (s₁ : ZMod d) + (s₂ : ZMod d) := by rw [hs₁_zero_mod, zero_add]
      _ = ((s₁ + s₂ : ℕ) : ZMod d) := by push_cast; rfl
      _ = (w : ZMod d) := by rw [hsum]
      _ = z := hw_mod
  exact Nat.find_min hex hs₂_lt ⟨hs₂, hs₂_mod⟩

private lemma box_mod_bijective {S S' : AddSubmonoid ℕ} {d n : ℕ} [NeZero d]
    (hd_pos : 0 < d) (hd_dvd : ∀ x ∈ S, d ∣ x) (hd_diff : InDiff S d) (h1_diff : InDiff S' 1)
    (hflat : IsFlatAlg S S') {s : Fin n → ℕ} {β : Fin n → ℕ} (hrect : IsRectangle S S' s β) :
    Function.Bijective
      (fun c : (∀ i : Fin n, Fin (β i)) ↦ ∑ i : Fin n, (c i : ℕ) • (s i : ZMod d)) := by
  let φ : (∀ i : Fin n, Fin (β i)) → ZMod d :=
    fun c ↦ ∑ i : Fin n, (c i : ℕ) • (s i : ZMod d)
  have hcast : ∀ ℓ : Fin n → ℕ,
      ((∑ i : Fin n, ℓ i • s i : ℕ) : ZMod d) = ∑ i : Fin n, ℓ i • (s i : ZMod d) := by
    intro ℓ
    push_cast
    simp [nsmul_eq_mul]
  refine ⟨?_, ?_⟩
  · intro c₁ c₂ hφeq
    let ℓ₁ : Fin n → ℕ := fun i ↦ (c₁ i : ℕ)
    let ℓ₂ : Fin n → ℕ := fun i ↦ (c₂ i : ℕ)
    have hbox₁ : InBox β ℓ₁ := fun i ↦ (c₁ i).isLt
    have hbox₂ : InBox β ℓ₂ := fun i ↦ (c₂ i).isLt
    have hap₁ : IsApery S S' (∑ i : Fin n, ℓ₁ i • s i) := hrect.2 ℓ₁ hbox₁
    have hap₂ : IsApery S S' (∑ i : Fin n, ℓ₂ i • s i) := hrect.2 ℓ₂ hbox₂
    have hmod : ((∑ i : Fin n, ℓ₁ i • s i : ℕ) : ZMod d) =
        ((∑ i : Fin n, ℓ₂ i • s i : ℕ) : ZMod d) := by
      rw [hcast ℓ₁, hcast ℓ₂]
      exact hφeq
    have hw_eq : (∑ i : Fin n, ℓ₁ i • s i) = ∑ i : Fin n, ℓ₂ i • s i :=
      apery_mod_inj hflat hd_diff hap₁ hap₂ hmod
    rcases hrect.1 (∑ i : Fin n, ℓ₁ i • s i) hap₁ with ⟨_, _, huniq⟩
    have hℓ_eq : ℓ₁ = ℓ₂ :=
      (huniq ℓ₁ ⟨hbox₁, rfl⟩).trans (huniq ℓ₂ ⟨hbox₂, hw_eq.symm⟩).symm
    funext i
    exact Fin.ext (congr_fun hℓ_eq i)
  · intro z
    rcases apery_mod_surj hd_pos hd_dvd h1_diff z with ⟨w, hw_ap, hw_mod⟩
    rcases hrect.1 w hw_ap with ⟨ℓ, ⟨hℓbox, hℓsum⟩, _⟩
    refine ⟨fun i ↦ ⟨ℓ i, hℓbox i⟩, ?_⟩
    dsimp [φ]
    rw [← hcast ℓ, hℓsum, hw_mod]

private lemma flatRectangleNonSingularNat_holds : FlatRectangleNonSingularNat := by
  classical
  intro S S' hS hS' hflat n s β hs hrect t B hfact
  rcases exists_gcd_diff hS' with ⟨d', hd'pos, hd'_dvd, ⟨a', ha'S', b', hb'S', hab'⟩⟩
  rcases hS with ⟨G, hGne, hGpos, hGcl⟩
  rcases hS' with ⟨G', hG'ne, hG'pos, hG'cl⟩
  let f : ℕ →+ ℕ :=
    { toFun := fun k ↦ d' * k
      map_zero' := mul_zero d'
      map_add' := mul_add d' }
  have hf : Function.Injective f := fun x y hxy ↦ Nat.eq_of_mul_eq_mul_left hd'pos hxy
  let divd : ℕ → ℕ := fun x ↦ x / d'
  have hdiv_S' : ∀ x ∈ S', f (divd x) = x := fun x hx ↦ Nat.mul_div_cancel' (hd'_dvd x hx)
  let G₁ : Finset ℕ := G.image divd
  let G'₁ : Finset ℕ := G'.image divd
  let S₁ : AddSubmonoid ℕ := AddSubmonoid.closure (G₁ : Set ℕ)
  let S'₁ : AddSubmonoid ℕ := AddSubmonoid.closure (G'₁ : Set ℕ)
  have hS₁_num : IsNumericalSemigroup S₁ := by
    refine ⟨G₁, hGne.image divd, ?_, rfl⟩
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨g, hg, rfl⟩
    have hgS' : g ∈ S' := hflat.1 (hGcl ▸ AddSubmonoid.subset_closure hg)
    have hmul : d' * divd g = g := hdiv_S' g hgS'
    have hg0 : 0 < g := hGpos g hg
    by_contra h0
    have h0' : divd g = 0 := by omega
    rw [h0', mul_zero] at hmul
    omega
  have hS₁_map : S₁.map f = S := by
    dsimp [S₁, G₁]
    rw [Finset.coe_image, map_closure_eq, ← Set.image_comp]
    have himg : (f ∘ divd) '' (G : Set ℕ) = (G : Set ℕ) := by
      ext x
      constructor
      · rintro ⟨g, hg, rfl⟩
        have hgS' : g ∈ S' := hflat.1 (hGcl ▸ AddSubmonoid.subset_closure hg)
        simpa [Function.comp] using (hdiv_S' g hgS').symm ▸ hg
      · intro hx
        have hxS' : x ∈ S' := hflat.1 (hGcl ▸ AddSubmonoid.subset_closure hx)
        exact ⟨x, hx, hdiv_S' x hxS'⟩
    rw [himg, hGcl]
  have hS'₁_map : S'₁.map f = S' := by
    dsimp [S'₁, G'₁]
    rw [Finset.coe_image, map_closure_eq, ← Set.image_comp]
    have himg : (f ∘ divd) '' (G' : Set ℕ) = (G' : Set ℕ) := by
      ext x
      constructor
      · rintro ⟨g, hg, rfl⟩
        have hgS' : g ∈ S' := hG'cl ▸ AddSubmonoid.subset_closure hg
        simpa [Function.comp] using (hdiv_S' g hgS').symm ▸ hg
      · intro hx
        have hxS' : x ∈ S' := hG'cl ▸ AddSubmonoid.subset_closure hx
        exact ⟨x, hx, hdiv_S' x hxS'⟩
    rw [himg, hG'cl]
  subst hS₁_map hS'₁_map
  rcases ha'S' with ⟨u, hu, rfl⟩
  rcases hb'S' with ⟨v, hv, rfl⟩
  have h1_diff : InDiff S'₁ 1 := by
    refine ⟨u, hu, v, hv, ?_⟩
    have h1 : (d' : ℤ) * ((u : ℤ) - (v : ℤ)) = (d' : ℤ) * 1 := by
      have hab'2 : ((d' * u : ℕ) : ℤ) - ((d' * v : ℕ) : ℤ) = (d' : ℤ) := hab'
      push_cast at hab'2
      linarith
    exact mul_left_cancel₀ (by omega : (d' : ℤ) ≠ 0) h1
  have hs_mem : ∀ i : Fin n, ∃ k ∈ S'₁, f k = s i := fun i ↦ by
    have hi : IsMinimalApery (S₁.map f) (S'₁.map f) (s i) := by
      change s i ∈ minimalAperySet (S₁.map f) (S'₁.map f)
      rw [← hs.2]
      exact ⟨i, rfl⟩
    exact hi.1.1
  have ht_mem : ∀ i : Fin n, ∃ k ∈ S₁, f k = t i := fun i ↦ (hfact i).1
  let s₁ : Fin n → ℕ := fun i ↦ Classical.choose (hs_mem i)
  let t₁ : Fin n → ℕ := fun i ↦ Classical.choose (ht_mem i)
  have hs₁_eq : f ∘ s₁ = s := funext fun i ↦ (Classical.choose_spec (hs_mem i)).2
  have ht₁_eq : f ∘ t₁ = t := funext fun i ↦ (Classical.choose_spec (ht_mem i)).2
  rw [← hs₁_eq] at hs hrect hfact
  rw [← ht₁_eq] at hfact
  have hflat₁ : IsFlatAlg S₁ S'₁ := (isFlatAlg_map_iff hf S₁ S'₁).mp hflat
  have hs₁ : IsMinimalEnumeration S₁ S'₁ s₁ := (isMinimalEnumeration_map_iff hf S₁ S'₁ s₁).mp hs
  have hrect₁ : IsRectangle S₁ S'₁ s₁ β := (isRectangle_map_iff hf S₁ S'₁ s₁ β).mp hrect
  have hfact₁ : IsRectangleFactorization S₁ s₁ β t₁ B :=
    (isRectangleFactorization_map_iff hf S₁ s₁ β t₁ B).mp hfact
  have hβ2 : ∀ i : Fin n, 2 ≤ β i := two_le_beta_of_isRectangle hs₁ hrect₁
  have hβ0 : ∀ i : Fin n, 0 < β i := fun i ↦ by have := hβ2 i; omega
  rcases exists_gcd_diff hS₁_num with ⟨d, hd_pos, hd_dvd, hd_diff⟩
  have : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
  let g : Fin n → ZMod d := fun i ↦ (s₁ i : ZMod d)
  let φ : (∀ i : Fin n, Fin (β i)) → ZMod d := fun c ↦ ∑ i : Fin n, (c i : ℕ) • g i
  have hφ_bij : Function.Bijective φ :=
    box_mod_bijective hd_pos hd_dvd hd_diff h1_diff hflat₁ hrect₁
  intro hdet0
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨v, hv_ne, hMv⟩
  have hchain : ∀ m : ℕ, m ≤ n →
      ∃ (J : Finset (Fin n)) (H : AddSubgroup (ZMod d)),
        J.card = m ∧
        (∀ x : ZMod d, x ∈ H ↔
          ∃ c : (∀ i : Fin n, Fin (β i)), (∀ i ∉ J, (c i : ℕ) = 0) ∧ φ c = x) ∧
        (∀ i ∈ J, v i = 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨∅, ⊥, rfl, ?_, by simp⟩
      intro x
      rw [AddSubgroup.mem_bot]
      constructor
      · rintro rfl
        refine ⟨fun i ↦ ⟨0, hβ0 i⟩, by simp, ?_⟩
        simp [φ]
      · rintro ⟨c, hc0, rfl⟩
        have hall0 : ∀ i : Fin n, (c i : ℕ) = 0 := fun i ↦ hc0 i (by simp)
        simp [φ, hall0]
    | succ m ih =>
      intro hm1
      rcases ih (by omega) with ⟨J, H, hJ_card, hHJ, hvJ⟩
      have hJ_lt : J.card < n := by omega
      rcases cyclic_hajos_step hd_pos hβ2 hφ_bij J hJ_lt H hHJ with
        ⟨j, H', hj_not_J, hβjg_H, hH'J⟩
      have hBj_out : ∀ m' : Fin n, m' ∉ J → B j m' = 0 := by
        intro m' hm'
        let bj : ∀ i : Fin n, Fin (β i) := fun i ↦ ⟨B j i, (hfact₁ j).2.1 i⟩
        have htj_zero : (t₁ j : ZMod d) = 0 :=
          (ZMod.natCast_eq_zero_iff (t₁ j) d).mpr (hd_dvd (t₁ j) (hfact₁ j).1)
        have hφ_bj : φ bj = β j • g j := by
          have hrel := congrArg (fun k : ℕ ↦ (k : ZMod d)) (hfact₁ j).2.2.2
          push_cast at hrel
          simp only [nsmul_eq_mul, htj_zero, zero_add] at hrel
          dsimp [φ, bj, g]
          simpa [nsmul_eq_mul] using hrel.symm
        rcases (hHJ (β j • g j)).mp hβjg_H with ⟨c, hc_supp, hc_eq⟩
        have hbj_eq : bj = c := hφ_bij.1 (hφ_bj.trans hc_eq.symm)
        have h1 := congrArg (fun w : (∀ i : Fin n, Fin (β i)) ↦ (w m' : ℕ)) hbj_eq
        exact h1.trans (hc_supp m' hm')
      have hvj : v j = 0 := by
        have hrow : ∑ m' : Fin n, logYZMatrix β B j m' * v m' = 0 := congr_fun hMv j
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hrow
        have hoff : ∑ m' ∈ Finset.univ.erase j, logYZMatrix β B j m' * v m' = 0 := by
          refine Finset.sum_eq_zero fun m' hm' ↦ ?_
          have hm'_ne : m' ≠ j := Finset.ne_of_mem_erase hm'
          by_cases hm'J : m' ∈ J
          · simp [hvJ m' hm'J]
          · have hB0 : B j m' = 0 := hBj_out m' hm'J
            have hj_ne : j ≠ m' := hm'_ne.symm
            simp [logYZMatrix, hj_ne, hB0]
        rw [hoff, add_zero] at hrow
        have hdiag : logYZMatrix β B j j = (β j : ℤ) := by simp [logYZMatrix]
        rw [hdiag] at hrow
        have hβ_ne : (β j : ℤ) ≠ 0 := by have := hβ2 j; omega
        exact (mul_eq_zero.mp hrow).resolve_left hβ_ne
      refine ⟨insert j J, H', ?_, hH'J, ?_⟩
      · simp [hj_not_J, hJ_card]
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiJ
        · exact hvj
        · exact hvJ i hiJ
  rcases hchain n (le_refl n) with ⟨J, _, hJ_card, _, hvJ⟩
  have hJ_univ : J = Finset.univ :=
    Finset.eq_univ_of_card J (by simpa using hJ_card)
  apply hv_ne
  funext i
  exact hvJ i (hJ_univ ▸ Finset.mem_univ i)

/-- Positive resolution of Huang–Jafari (2019), Section 4, Questions 4.13 (Question 2):
Every rectangle of Apéry monomials of a flat numerical semigroup algebra is non-singular. -/
theorem huang_jafari_flat_rectangle_nonsingular : FlatRectangleNonSingular :=
  flatRectangleNonSingular_iff_nat.mpr flatRectangleNonSingularNat_holds

end HuangJafari

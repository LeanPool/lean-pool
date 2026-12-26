/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Sweep

/-! # Extremal activity of planar sweeps -/

@[expose] public section

namespace Halving

open Finset

namespace Sweep

variable {ι : Type*} [Fintype ι] (C : Sweep ι)

theorem mem_marked {k : ℕ} {s : ℝ} {i : ι} :
    i ∈ C.marked k s ↔ (univ.filter fun j => C.val i s < C.val j s).card < k := by
  unfold marked
  rw [mem_filter]
  simp only [mem_univ, true_and]

theorem marked_of_lt {k : ℕ} {s : ℝ} {i j : ι} (hi : i ∈ C.marked k s)
    (hij : C.val i s < C.val j s) : j ∈ C.marked k s := by
  rw [mem_marked] at hi ⊢
  refine lt_of_le_of_lt (card_le_card ?_) hi
  intro r hr
  simp only [mem_filter, mem_univ, true_and] at hr ⊢
  exact hij.trans hr

theorem lt_of_not_marked {k : ℕ} {s : ℝ} {i j : ι} (hi : i ∉ C.marked k s)
    (hj : j ∈ C.marked k s) : C.val i s < C.val j s := by
  by_contra h
  replace h := not_lt.1 h
  apply hi
  rw [mem_marked] at hj ⊢
  refine lt_of_le_of_lt (card_le_card ?_) hj
  intro r hr
  simp only [mem_filter, mem_univ, true_and] at hr ⊢
  exact lt_of_le_of_lt h hr

theorem card_marked {k : ℕ} {s : ℝ} (hs : C.Generic s) :
    (C.marked k s).card = min k (Fintype.card ι) := by
  classical
  set rk : ι → ℕ := fun i => (univ.filter fun j => C.val i s < C.val j s).card with hrk
  have hlt : ∀ i, rk i < Fintype.card ι := by
    intro i
    rw [← card_univ]
    exact card_lt_card (filter_ssubset.2 ⟨i, mem_univ _, lt_irrefl _⟩)
  have hanti : ∀ i j, C.val i s < C.val j s → rk j < rk i := by
    intro i j hij
    apply card_lt_card
    rw [ssubset_iff_of_subset]
    · exact ⟨j, by simp [hij], by simp⟩
    · intro r hr
      simp only [mem_filter, mem_univ, true_and] at hr ⊢
      exact hij.trans hr
  have hinj : Function.Injective rk := by
    intro i j hij
    by_contra hne
    have hv : C.val i s ≠ C.val j s := fun h => hne (hs h)
    rcases lt_or_gt_of_ne hv with h | h
    · exact (hanti i j h).ne hij.symm
    · exact (hanti j i h).ne hij
  have himg : univ.image rk = range (Fintype.card ι) := by
    apply eq_of_subset_of_card_le
    · intro n hn
      obtain ⟨i, -, rfl⟩ := mem_image.1 hn
      exact mem_range.2 (hlt i)
    · rw [card_image_of_injective _ hinj, card_range, card_univ]
  have hm : C.marked k s = univ.filter fun i => rk i < k := by
    ext i
    rw [mem_marked]
    simp [hrk]
  rw [hm, ← card_image_of_injective _ hinj, ← filter_image (p := (· < k)), himg]
  have : (range (Fintype.card ι)).filter (· < k) = range (min k (Fintype.card ι)) := by
    ext n
    simp only [mem_filter, mem_range, lt_min_iff]
    tauto
  rw [this, card_range]

theorem Active.mono {k : ℕ} {u v U V : ℝ} {i : ι} (h : C.Active k u v i) (hU : U ≤ u)
    (hV : v ≤ V) : C.Active k U V i := by
  obtain ⟨s, t, hus, hsv, hut, htv, hs, ht, his, hit⟩ := h
  exact ⟨s, t, hU.trans hus, hsv.trans hV, hU.trans hut, htv.trans hV, hs, ht, his, hit⟩

theorem activity_mono (k : ℕ) {u v U V : ℝ} (hU : U ≤ u) (hV : v ≤ V) :
    C.activity k u v ≤ C.activity k U V := by
  classical
  unfold activity
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact Active.mono C hi hU hV

theorem activity_le_card (k : ℕ) (u v : ℝ) : C.activity k u v ≤ Fintype.card ι := by
  classical
  unfold activity
  exact (card_filter_le _ _).trans_eq card_univ

section Comp

variable {κ : Type*} (g : κ → ι) (hg : Function.Injective g)

omit [Fintype ι] in
/-- The comp given by `⟨C.x ∘ g, C.y ∘ g, C.hx.comp hg⟩`. -/
def comp : Sweep κ := ⟨C.x ∘ g, C.y ∘ g, C.hx.comp hg⟩

omit [Fintype ι] in
theorem generic_comp {s : ℝ} (hs : C.Generic s) : (C.comp g hg).Generic s :=
  fun _ _ h => hg (hs h)

variable [Fintype κ] [DecidableEq ι]

theorem comp_marked {k : ℕ} {s : ℝ} (i : κ) :
    i ∈ (C.comp g hg).marked ((univ.filter fun j => g j ∈ C.marked k s).card) s ↔
      g i ∈ C.marked k s := by
  rw [mem_marked]
  constructor
  · intro h
    by_contra hi
    refine absurd h (not_lt.2 (card_le_card ?_))
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact C.lt_of_not_marked hi hj
  · intro hi
    apply card_lt_card
    rw [ssubset_iff_of_subset]
    · exact ⟨i, by simp [hi], by simp⟩
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact C.marked_of_lt hi hj

include hg in
theorem card_comp_marked_eq {k : ℕ} {U V s t : ℝ} {A : Finset ι}
    (hgA : ∀ i, g i ∈ A) (hAg : ∀ a ∈ A, ∃ i, g i = a)
    (hA : ∀ j, j ∉ A → ¬ C.Active k U V j)
    (hs : C.Generic s) (ht : C.Generic t) (hUs : U ≤ s) (hsV : s ≤ V) (hUt : U ≤ t)
    (htV : t ≤ V) :
    (univ.filter fun j => g j ∈ C.marked k s).card =
      (univ.filter fun j => g j ∈ C.marked k t).card := by
  classical
  have key : ∀ s, (univ.filter fun j => g j ∈ C.marked k s).card =
      ((C.marked k s).filter fun j => j ∈ A).card := by
    intro s
    rw [← card_image_of_injective _ hg]
    congr 1
    ext a
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, hgA i⟩
    · rintro ⟨ha, haA⟩
      obtain ⟨i, rfl⟩ := hAg a haA
      exact ⟨i, ha, rfl⟩
  have hout : ((C.marked k s).filter fun j => ¬ j ∈ A) =
      ((C.marked k t).filter fun j => ¬ j ∈ A) := by
    ext j
    simp only [mem_filter]
    constructor
    · rintro ⟨hj, hjA⟩
      refine ⟨?_, hjA⟩
      by_contra hjt
      exact hA j hjA ⟨s, t, hUs, hsV, hUt, htV, hs, ht, hj, hjt⟩
    · rintro ⟨hj, hjA⟩
      refine ⟨?_, hjA⟩
      by_contra hjs
      exact hA j hjA ⟨t, s, hUt, htV, hUs, hsV, ht, hs, hj, hjs⟩
  have h1 := card_filter_add_card_filter_not (s := C.marked k s) (fun j => j ∈ A)
  have h2 := card_filter_add_card_filter_not (s := C.marked k t) (fun j => j ∈ A)
  rw [C.card_marked hs] at h1
  rw [C.card_marked ht] at h2
  rw [hout] at h1
  rw [key s, key t]
  omega

end Comp

theorem exists_restrict (k : ℕ) {U V : ℝ} (hU : C.Generic U) (hUV : U ≤ V) :
    ∃ (n : ℕ) (D : Sweep (Fin n)) (k' : ℕ), n = C.activity k U V ∧
      (∀ s, C.Generic s → D.Generic s) ∧
      ∀ u v, U ≤ u → v ≤ V → C.activity k u v ≤ D.activity k' u v := by
  classical
  set A : Finset ι := univ.filter fun i => C.Active k U V i with hAdef
  have hAcard : C.activity k U V = A.card := by
    rw [hAdef]
    unfold activity
    congr 1
  let e := A.equivFin
  let g : Fin A.card → ι := fun i => (e.symm i).val
  have hg : Function.Injective g := fun i j h => e.symm.injective (Subtype.ext h)
  have hgA : ∀ i, g i ∈ A := fun i => (e.symm i).property
  have hAg : ∀ a ∈ A, ∃ i, g i = a := fun a ha => ⟨e ⟨a, ha⟩, by simp [g]⟩
  have hA : ∀ j, j ∉ A → ¬ C.Active k U V j := by
    intro j hj hact
    exact hj (by simp [hAdef, hact])
  let k' := (univ.filter fun j => g j ∈ C.marked k U).card
  have transfer : ∀ s, C.Generic s → U ≤ s → s ≤ V → ∀ i,
      i ∈ (C.comp g hg).marked k' s ↔ g i ∈ C.marked k s := by
    intro s hs hUs hsV i
    have hk : k' = (univ.filter fun j => g j ∈ C.marked k s).card :=
      C.card_comp_marked_eq g hg hgA hAg hA hU hs le_rfl hUV hUs hsV
    rw [hk]
    exact C.comp_marked g hg i
  refine ⟨A.card, C.comp g hg, k', hAcard, fun s hs => C.generic_comp g hg hs, ?_⟩
  intro u v hUu hvV
  have hsub : (univ.filter fun i => C.Active k u v i) ⊆
      (univ.filter fun i => (C.comp g hg).Active k' u v i).image g := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    obtain ⟨i', rfl⟩ := hAg i (by simp [hAdef, Active.mono C hi hUu hvV])
    refine mem_image.2 ⟨i', ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    obtain ⟨s, t, hus, hsv, hut, htv, hs, ht, his, hit⟩ := hi
    refine ⟨s, t, hus, hsv, hut, htv, C.generic_comp g hg hs, C.generic_comp g hg ht, ?_, ?_⟩
    · exact (transfer s hs (hUu.trans hus) (hsv.trans hvV) i').2 his
    · exact fun h => hit ((transfer t ht (hUu.trans hut) (htv.trans hvV) i').1 h)
  unfold activity
  exact (card_le_card hsub).trans card_image_le

end Sweep

namespace Intervals

variable {ι : Type*} [Fintype ι] {C : Sweep ι} {n : ℕ} (I : Intervals C n)

theorem u_mono {t t' : Fin n} (h : t ≤ t') : I.u t ≤ I.u t' := by
  rcases h.lt_or_eq with h | rfl
  · exact ((I.lt t).trans_le (I.disj t t' h)).le
  · exact le_rfl

theorem v_mono {t t' : Fin n} (h : t ≤ t') : I.v t ≤ I.v t' := by
  rcases h.lt_or_eq with h | rfl
  · exact ((I.disj t t' h).trans_lt (I.lt t')).le
  · exact le_rfl

end Intervals

theorem zero_mem_AValues (m : ℕ) : (0 : ℝ) ∈ AValues m := by
  let C : Sweep (Fin 1) := ⟨fun _ => 0, fun _ => 0, fun a b _ => Subsingleton.elim a b⟩
  have hgen : ∀ s, C.Generic s := fun s a b _ => Subsingleton.elim a b
  let I : Intervals C m :=
    { u := fun i => 2 * ((i : ℕ) : ℝ)
      v := fun i => 2 * ((i : ℕ) : ℝ) + 1
      gen_u := fun _ => hgen _
      gen_v := fun _ => hgen _
      lt := fun _ => by linarith
      disj := fun i j hij => by
        have h : (i : ℕ) + 1 ≤ (j : ℕ) := hij
        have h' : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
        linarith }
  exact ⟨le_rfl, 1, C, 0, I, one_pos, fun _ => by simp⟩

theorem AValues_bddAbove {m : ℕ} (hm : 1 ≤ m) : BddAbove (AValues m) := by
  refine ⟨1, ?_⟩
  rintro a ⟨-, N, C, k, I, hN, hI⟩
  have h1 := hI ⟨0, hm⟩
  have h2 : (C.activity k (I.u ⟨0, hm⟩) (I.v ⟨0, hm⟩) : ℝ) ≤ N := by
    exact_mod_cast (C.activity_le_card k _ _).trans_eq (Fintype.card_fin N)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  exact le_of_mul_le_mul_right (by linarith : a * N ≤ 1 * N) hNpos

theorem A_nonneg (m : ℕ) : 0 ≤ A m := by
  exact Real.sSup_nonneg fun a ha => ha.1

theorem A_le_one {m : ℕ} (hm : 1 ≤ m) : A m ≤ 1 := by
  apply Real.sSup_le _ zero_le_one
  rintro a ⟨-, N, C, k, I, hN, hI⟩
  have h1 := hI ⟨0, hm⟩
  have h2 : (C.activity k (I.u ⟨0, hm⟩) (I.v ⟨0, hm⟩) : ℝ) ≤ N := by
    exact_mod_cast (C.activity_le_card k _ _).trans_eq (Fintype.card_fin N)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  exact le_of_mul_le_mul_right (by linarith : a * N ≤ 1 * N) hNpos

theorem A_succ_le {m : ℕ} (hm : 1 ≤ m) : A (m + 1) ≤ A m := by
  apply csSup_le_csSup (AValues_bddAbove hm) ⟨0, zero_mem_AValues _⟩
  rintro a ⟨ha, N, C, k, I, hN, hI⟩
  refine ⟨ha, N, C, k,
    { u := fun i => I.u i.castSucc
      v := fun i => I.v i.castSucc
      gen_u := fun i => I.gen_u _
      gen_v := fun i => I.gen_v _
      lt := fun i => I.lt _
      disj := fun i j h => I.disj _ _ (Fin.castSucc_lt_castSucc_iff.2 h) }, hN, fun t => hI _⟩

theorem A_mul_le {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l) : A (m * l) ≤ A m * A l := by
  have hAm := A_nonneg m
  have hAl := A_nonneg l
  apply Real.sSup_le _ (mul_nonneg hAm hAl)
  rintro a ⟨ha0, N, C, k, I, hN, hI⟩
  rcases ha0.eq_or_lt with rfl | ha
  · exact mul_nonneg hAm hAl
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hidx : ∀ (j : Fin m) (r : Fin l), (j : ℕ) * l + r < m * l := by
    intro j r
    have h1 : ((j : ℕ) + 1) * l ≤ m * l := Nat.mul_le_mul_right _ j.isLt
    have h2 : (r : ℕ) < l := r.isLt
    rw [add_mul, one_mul] at h1
    omega
  let idx : Fin m → Fin l → Fin (m * l) := fun j r => ⟨j * l + r, hidx j r⟩
  let r0 : Fin l := ⟨0, hl⟩
  let r1 : Fin l := ⟨l - 1, by omega⟩
  let U : Fin m → ℝ := fun j => I.u (idx j r0)
  let V : Fin m → ℝ := fun j => I.v (idx j r1)
  have hsub_u : ∀ j r, U j ≤ I.u (idx j r) := by
    intro j r
    apply I.u_mono
    simp only [idx, r0, Fin.mk_le_mk]
    omega
  have hsub_v : ∀ j r, I.v (idx j r) ≤ V j := by
    intro j r
    apply I.v_mono
    have := r.isLt
    simp only [idx, r1, Fin.mk_le_mk]
    omega
  have hUV : ∀ j, U j < V j := fun j => (I.lt _).trans_le (hsub_v j r0)
  let J : Intervals C m :=
    { u := U
      v := V
      gen_u := fun j => I.gen_u _
      gen_v := fun j => I.gen_v _
      lt := hUV
      disj := fun j j' h => by
        apply I.disj
        have h1 : ((j : ℕ) + 1) * l ≤ (j' : ℕ) * l := Nat.mul_le_mul_right _ h
        rw [add_mul, one_mul] at h1
        simp only [idx, r0, r1, Fin.mk_lt_mk]
        omega }
  let n : Fin m → ℕ := fun j => C.activity k (U j) (V j)
  have hact_le : ∀ j r, C.activity k (I.u (idx j r)) (I.v (idx j r)) ≤ n j :=
    fun j r => C.activity_mono k (hsub_u j r) (hsub_v j r)
  have hblock : ∀ j, a * N ≤ A l * n j := by
    intro j
    obtain ⟨n', D, k', hn', hgen, hact⟩ := C.exists_restrict k (I.gen_u (idx j r0)) (hUV j).le
    have hn'pos : (0 : ℝ) < n' := by
      have h1 := hI (idx j r0)
      have h2 : (C.activity k (I.u (idx j r0)) (I.v (idx j r0)) : ℝ) ≤ n' := by
        rw [hn']
        exact_mod_cast hact_le j r0
      have h3 : 0 < a * N := mul_pos ha hNpos
      linarith
    let K : Intervals D l :=
      { u := fun r => I.u (idx j r)
        v := fun r => I.v (idx j r)
        gen_u := fun r => hgen _ (I.gen_u _)
        gen_v := fun r => hgen _ (I.gen_v _)
        lt := fun r => I.lt _
        disj := fun r r' h => by
          apply I.disj
          simp only [idx, Fin.mk_lt_mk]
          have : (r : ℕ) < r' := h
          omega }
    have hmem : a * N / n' ∈ AValues l := by
      refine ⟨by positivity, n', D, k', K, by exact_mod_cast hn'pos, fun r => ?_⟩
      rw [div_mul_cancel₀ _ hn'pos.ne']
      have h1 := hI (idx j r)
      have h2 : C.activity k (I.u (idx j r)) (I.v (idx j r)) ≤ D.activity k' (K.u r) (K.v r) :=
        hact _ _ (hsub_u j r) (hsub_v j r)
      have h3 : (C.activity k (I.u (idx j r)) (I.v (idx j r)) : ℝ) ≤
          D.activity k' (K.u r) (K.v r) := by exact_mod_cast h2
      linarith
    have hle := le_csSup (AValues_bddAbove hl) hmem
    rw [div_le_iff₀ hn'pos] at hle
    have : (n' : ℝ) = n j := by rw [hn']
    rw [this] at hle
    exact hle
  obtain ⟨j0, -, hj0⟩ := univ.exists_min_image n (univ_nonempty_iff.2 ⟨⟨0, hm⟩⟩)
  have hmem : (n j0 : ℝ) / N ∈ AValues m := by
    refine ⟨by positivity, N, C, k, J, hN, fun j => ?_⟩
    rw [div_mul_cancel₀ _ hNpos.ne']
    exact_mod_cast hj0 j (mem_univ _)
  have hle := le_csSup (AValues_bddAbove hm) hmem
  have h2 : (n j0 : ℝ) ≤ A m * N := by rwa [div_le_iff₀ hNpos] at hle
  have h1 := hblock j0
  have h3 : a * N ≤ A m * A l * N := by nlinarith
  exact le_of_mul_le_mul_right h3 hNpos

end Halving

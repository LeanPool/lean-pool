/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Ported to Lean Pool's module layout, dependency pins, and source standards.
module

public import LeanPool.CyclicRainbowFacets.Defs
public import LeanPool.CyclicRainbowFacets.KSSCnt

/-! # Insertion, deletion, and contraction of Gale facets -/

@[expose] public section

namespace KSS2301

/-! # Surgery lemmas: deleting an unused vertex, peeling shared vertices, contracting an edge -/

theorem lt_of_up {g x n : ℕ} (h : up g x < n + 1) (hgn : g ≤ n) : x < n := by
  unfold up at h; split_ifs at h <;> omega

theorem up_lt {g x n : ℕ} (h : x < n) : up g x < n + 1 := by
  unfold up; split_ifs <;> omega

theorem exists_lift (g k : ℕ) (c' : ℕ → ℕ) :
    ∃ c : ℕ → ℕ, (∀ x, c (up g x) = c' x) ∧ c g = k := by
  refine ⟨fun y => if y = g then k else c' (if y < g then y else y - 1), ?_, ?_⟩
  · intro x
    have h1 := up_ne g x
    change (if up g x = g then k else c' (if up g x < g then up g x else up g x - 1)) = c' x
    rw [ifn h1]
    congr 1
    unfold up; split_ifs <;> omega
  · change (if g = g then k else _) = k
    rw [ifp rfl]

theorem rb_del {c c' : ℕ → ℕ} {g : ℕ} {F : Finset ℕ} (hR : Rb c F)
    (hc : ∀ x, c (up g x) = c' x) : Rb c' (del g F) := by
  intro x hx y hy hxy
  rw [mem_del] at hx hy
  apply up_inj g
  apply hR _ hx _ hy
  rw [hc, hc]; exact hxy

theorem rb_ins {c c' : ℕ → ℕ} {g : ℕ} {F : Finset ℕ} (hR : Rb c' F)
    (hc : ∀ x, c (up g x) = c' x) : Rb c (ins g F) := by
  intro a ha b hb hab
  rw [mem_ins] at ha hb
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  rw [hc, hc] at hab
  rw [hR x hx y hy hab]

theorem del_inj_mem {g : ℕ} {F G : Finset ℕ} (hF : g ∈ F) (hG : g ∈ G)
    (h : del g F = del g G) : F = G := by
  ext y
  by_cases hy : y = g
  · rw [hy]; exact ⟨fun _ => hG, fun _ => hF⟩
  · obtain ⟨x, rfl⟩ := exists_up hy
    rw [← mem_del, ← mem_del, h]

theorem cnt_swap {F M : Finset ℕ} {a : ℕ} (h : ∀ z, z ≠ a → z ≠ a + 1 → (z ∈ F ↔ z ∈ M))
    (h1 : a ∈ F ↔ a + 1 ∈ M) (h2 : a + 1 ∈ F ↔ a ∈ M) (y : ℕ) (hy : y ≤ a ∨ a + 2 ≤ y) :
    cnt M y = cnt F y := by
  have e0 : ∀ y, y ≤ a → cnt M y = cnt F y := by
    intro y hy
    exact cnt_congr (fun z hz => (h z (by omega) (by omega)).symm)
  have eM : cnt M (a + 2) = cnt M a + (if a ∈ M then 1 else 0) + (if a + 1 ∈ M then 1 else 0) :=
    rfl
  have eF : cnt F (a + 2) = cnt F a + (if a ∈ F then 1 else 0) + (if a + 1 ∈ F then 1 else 0) :=
    rfl
  have i1 : ((if a ∈ F then 1 else 0 : ℕ)) = (if a + 1 ∈ M then 1 else 0) := if_congr h1 rfl rfl
  have i2 : ((if a + 1 ∈ F then 1 else 0 : ℕ)) = (if a ∈ M then 1 else 0) := if_congr h2 rfl rfl
  rcases hy with hy | hy
  · exact e0 y hy
  · have h3 := cnt_congr_Ico (F := F) (G := M) hy (fun z hz _ => h z (by omega) (by omega))
    have h4 := e0 a le_rfl
    omega

theorem gale_del_swap {n D a g : ℕ} {F M : Finset ℕ} (hF : Gale (n + 1) D F)
    (hga : g = a ∨ g = a + 1) (han : a + 1 ≤ n) (hgM : g ∉ M) (haM : a ∈ M ∨ a + 1 ∈ M)
    (h : ∀ z, z ≠ a → z ≠ a + 1 → (z ∈ F ↔ z ∈ M))
    (h1 : a ∈ F ↔ a + 1 ∈ M) (h2 : a + 1 ∈ F ↔ a ∈ M) : Gale n D (del g M) := by
  have hgn : g ≤ n := by omega
  have hsw := cnt_swap h h1 h2
  have hMlt : ∀ x ∈ M, x < n + 1 := by
    intro x hx
    by_cases hxa : x = a
    · omega
    · by_cases hxa' : x = a + 1
      · omega
      · exact hF.lt ((h x hxa hxa').mpr hx)
  have hc : ∀ x, cnt (del g M) x = cnt M (up g x) := by
    intro x
    have := cnt_del g M x
    rw [ifn (fun h => hgM h.1)] at this
    omega
  have key : ∀ x, x < n → x ∉ del g M → up g x ∉ F ∧ cnt (del g M) x = cnt F (up g x) := by
    intro x hx hxM
    rw [mem_del] at hxM
    have hne := up_ne g x
    have hxa : up g x ≠ a := by
      intro e
      rcases hga with hg | hg
      · exact hne (e.trans hg.symm)
      · rcases haM with hm | hm
        · exact hxM (by rw [e]; exact hm)
        · exact hgM (by rw [hg]; exact hm)
    have hxa' : up g x ≠ a + 1 := by
      intro e
      rcases hga with hg | hg
      · rcases haM with hm | hm
        · exact hgM (by rw [hg]; exact hm)
        · exact hxM (by rw [e]; exact hm)
      · exact hne (e.trans hg.symm)
    refine ⟨fun hf => hxM ((h _ hxa hxa').mp hf), ?_⟩
    rw [hc, hsw]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [mem_del] at hx
    exact lt_of_up (hMlt _ hx) hgn
  · rw [hc, up_of_ge hgn, hsw (n + 1) (Or.inr (by omega))]; exact hF.2.1
  · intro x y hx hy hxM hyM
    obtain ⟨hx1, hx2⟩ := key x hx hxM
    obtain ⟨hy1, hy2⟩ := key y hy hyM
    rw [hx2, hy2]
    exact hF.par (up_lt hx) (up_lt hy) hx1 hy1

private theorem adjacent_swap_memberships {a : ℕ} {F X : Finset ℕ}
    (hsw : (a ∈ F ∧ a + 1 ∉ F ∧ a ∉ X ∧ a + 1 ∈ X) ∨
      (a ∉ F ∧ a + 1 ∈ F ∧ a ∈ X ∧ a + 1 ∉ X)) :
    (a ∈ F ↔ a + 1 ∈ X) ∧ (a + 1 ∈ F ↔ a ∈ X) ∧ (a ∈ X ∨ a + 1 ∈ X) := by
  rcases hsw with ⟨hF, hFnext, hX, hXnext⟩ | ⟨hF, hFnext, hX, hXnext⟩
  · exact ⟨iff_of_true hF hXnext, iff_of_false hFnext hX, Or.inr hXnext⟩
  · exact ⟨iff_of_false hF hXnext, iff_of_true hFnext hX, Or.inl hX⟩

theorem swap_contra {n D a z : ℕ} {F X : Finset ℕ} (hF : Gale (n + 1) D F)
    (hX : Gale (n + 1) D X) (han : a + 1 ≤ n)
    (h : ∀ z, z ≠ a → z ≠ a + 1 → (z ∈ F ↔ z ∈ X))
    (hsw : (a ∈ F ∧ a + 1 ∉ F ∧ a ∉ X ∧ a + 1 ∈ X) ∨ (a ∉ F ∧ a + 1 ∈ F ∧ a ∈ X ∧ a + 1 ∉ X))
    (hz : z < n + 1) (hzF : z ∉ F) (hzX : z ∉ X) : False := by
  have hza : z ≠ a ∧ z ≠ a + 1 := by
    rcases hsw with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact ⟨fun e => hzF (by rw [e]; exact h1), fun e => hzX (by rw [e]; exact h4)⟩
    · exact ⟨fun e => hzX (by rw [e]; exact h3), fun e => hzF (by rw [e]; exact h2)⟩
  obtain ⟨hfirst, hsecond, _⟩ := adjacent_swap_memberships hsw
  have hs := cnt_swap h hfirst hsecond
  have ez : cnt X z = cnt F z := hs z (by omega)
  have ea : cnt X a = cnt F a := hs a (Or.inl le_rfl)
  rcases hsw with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · have p1 := hF.par hz (by omega : a + 1 < n + 1) hzF h2
    have p2 := hX.par hz (by omega : a < n + 1) hzX h3
    rw [cnt_succ_mem h1] at p1
    omega
  · have p1 := hF.par hz (by omega : a < n + 1) hzF h1
    have p2 := hX.par hz (by omega : a + 1 < n + 1) hzX h4
    rw [cnt_succ_mem h3] at p2
    omega

/-- **Lemma B** (deleting an unused vertex and cloning the colour of a neighbour). -/
theorem valid_unused {n D g u : ℕ} {τ σ : Finset ℕ} {c' : ℕ → ℕ}
    (hτ : Gale (n + 1) D τ) (hσ : Gale (n + 1) D σ) (hne : τ ≠ σ)
    (hgτ : g ∉ τ) (hgσ : g ∉ σ) (hgn : g ≤ n) (hu : u + 1 = g ∨ u = g + 1) (hun : u ≤ n)
    (hv : Valid n D (del g τ) (del g σ) c') : ∃ c, Valid (n + 1) D τ σ c := by
  obtain ⟨hlt, hRτ, hRσ, huniq⟩ := hv
  have hug : u ≠ g := by omega
  obtain ⟨xu, hxu⟩ := exists_up hug
  obtain ⟨c, hc, hcg⟩ := exists_lift g (c' xu) c'
  have hcu : c g = c u := by rw [hcg, ← hxu, hc]
  have hbound : ∀ y, y < n + 1 → y ≠ g → ∃ x, x < n ∧ up g x = y := by
    intro y hy hyg
    obtain ⟨x, rfl⟩ := exists_up hyg
    exact ⟨x, lt_of_up hy hgn, rfl⟩
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · intro y hy
    by_cases hyg : y = g
    · obtain ⟨x, hx, hxy⟩ := hbound u (by omega) hug
      rw [hyg, hcu, ← hxy, hc]; exact hlt x hx
    · obtain ⟨x, hx, rfl⟩ := hbound y hy hyg
      rw [hc]; exact hlt x hx
  · rw [← ins_del hgτ]; exact rb_ins hRτ hc
  · rw [← ins_del hgσ]; exact rb_ins hRσ hc
  · intro F hF hR
    by_cases hgF : g ∈ F
    · exfalso
      have huF : u ∉ F := fun h => hug (hR u h g hgF hcu.symm)
      obtain ⟨a, hga, hua, han⟩ : ∃ a, (g = a ∨ g = a + 1) ∧
          ((g = a ∧ u = a + 1) ∨ (g = a + 1 ∧ u = a)) ∧ a + 1 ≤ n := by
        rcases hu with h | h
        · exact ⟨u, Or.inr h.symm, Or.inr ⟨h.symm, rfl⟩, by omega⟩
        · exact ⟨g, Or.inl rfl, Or.inl ⟨rfl, h⟩, by omega⟩
      obtain ⟨M, hMmem⟩ : ∃ M : Finset ℕ, ∀ z, z ∈ M ↔ z = u ∨ (z ≠ g ∧ z ∈ F) :=
        ⟨insert u (F.erase g), by intro z; simp [Finset.mem_insert, Finset.mem_erase]⟩
      have hgM : g ∉ M := by
        rw [hMmem]
        rintro (h | ⟨h, _⟩)
        · exact hug h.symm
        · exact h rfl
      have huM : u ∈ M := by rw [hMmem]; exact Or.inl rfl
      have hMF : ∀ z, z ≠ a → z ≠ a + 1 → (z ∈ F ↔ z ∈ M) := by
        intro z h1 h2
        rw [hMmem]
        have : z ≠ u ∧ z ≠ g := by omega
        constructor
        · exact fun h => Or.inr ⟨this.2, h⟩
        · rintro (h | ⟨_, h⟩)
          · exact absurd h this.1
          · exact h
      have hsw : (a ∈ F ∧ a + 1 ∉ F ∧ a ∉ M ∧ a + 1 ∈ M) ∨
          (a ∉ F ∧ a + 1 ∈ F ∧ a ∈ M ∧ a + 1 ∉ M) := by
        rcases hua with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          rw [h1] at hgF hgM
          rw [h2] at huF huM
          exact ⟨hgF, huF, hgM, huM⟩
        · right
          rw [h1] at hgF hgM
          rw [h2] at huF huM
          exact ⟨huF, hgF, huM, hgM⟩
      obtain ⟨h1, h2, haM⟩ := adjacent_swap_memberships hsw
      have hGM : Gale n D (del g M) := gale_del_swap hF hga han hgM haM hMF h1 h2
      have hRM : Rb c' (del g M) := by
        apply rb_del _ hc
        intro x hx y hy hxy
        rw [hMmem] at hx hy
        rcases hx with hx | ⟨hxg, hxF⟩ <;> rcases hy with hy | ⟨hyg, hyF⟩
        · rw [hx, hy]
        · exfalso; rw [hx] at hxy; exact hyg (hR g hgF y hyF (hcu.trans hxy)).symm
        · exfalso; rw [hy] at hxy; exact hxg (hR g hgF x hxF (hcu.trans hxy.symm)).symm
        · exact hR x hxF y hyF hxy
      have hMX : M = τ ∨ M = σ := by
        rcases huniq _ hGM hRM with h | h
        · left; exact del_inj hgM hgτ h
        · right; exact del_inj hgM hgσ h
      have hz : ∀ X Y : Finset ℕ, Gale (n + 1) D X → Gale (n + 1) D Y → X ≠ Y → M = X →
          g ∉ Y → False := by
        intro X Y hX hY hXY hMX hgY
        obtain ⟨z, hzY, hzX⟩ : ∃ z, z ∈ Y ∧ z ∉ X := by
          by_contra hcon
          push Not at hcon
          apply hXY
          exact (Finset.eq_of_subset_of_card_le hcon (by rw [hX.card, hY.card])).symm
        have hzF : z ∉ F := by
          intro hzF
          apply hzX; rw [← hMX, hMmem]
          exact Or.inr ⟨fun e => hgY (by rw [← e]; exact hzY), hzF⟩
        rw [← hMX] at hX hzX
        exact swap_contra hF hX han hMF hsw (hY.lt hzY) hzF hzX
      rcases hMX with h | h
      · exact hz τ σ hτ hσ hne h hgσ
      · exact hz σ τ hσ hτ (Ne.symm hne) h hgτ
    · have hG := gale_del hF hgF hgn
      have hR' := rb_del hR hc
      rcases huniq _ hG hR' with h | h
      · left; exact del_inj hgF hgτ h
      · right; exact del_inj hgF hgσ h

/-- Peeling a shared vertex at the first or last position, with a fresh colour. -/
theorem valid_peel {n D g : ℕ} {τ σ : Finset ℕ} {c' : ℕ → ℕ}
    (hτ : Gale (n + 1) (D + 1) τ) (hσ : Gale (n + 1) (D + 1) σ)
    (hgτ : g ∈ τ) (hgσ : g ∈ σ) (hg : g = 0 ∨ g = n)
    (hv : Valid n D (del g τ) (del g σ) c') : ∃ c, Valid (n + 1) (D + 1) τ σ c := by
  obtain ⟨hlt, hRτ, hRσ, huniq⟩ := hv
  have hgn : g ≤ n := by have := hτ.lt hgτ; omega
  obtain ⟨c, hc, hcg⟩ := exists_lift g D c'
  have hcol : ∀ y, y < n + 1 → y ≠ g → c y < D := by
    intro y hy hyg
    obtain ⟨x, rfl⟩ := exists_up hyg
    rw [hc]; exact hlt x (lt_of_up hy hgn)
  have hcb : ∀ y, y < n + 1 → c y < D + 1 := by
    intro y hy
    by_cases hyg : y = g
    · rw [hyg, hcg]; omega
    · have := hcol y hy hyg; omega
  have hRb : ∀ F : Finset ℕ, (∀ x ∈ F, x < n + 1) → Rb c' (del g F) → Rb c F := by
    intro F hF hR x hx y hy hxy
    by_cases hxg : x = g
    · by_cases hyg : y = g
      · rw [hxg, hyg]
      · exfalso
        have := hcol y (hF y hy) hyg
        rw [hxg, hcg] at hxy; omega
    · by_cases hyg : y = g
      · exfalso
        have := hcol x (hF x hx) hxg
        rw [hyg, hcg] at hxy; omega
      · obtain ⟨x', rfl⟩ := exists_up hxg
        obtain ⟨y', rfl⟩ := exists_up hyg
        rw [hc, hc] at hxy
        rw [hR x' (mem_del.mpr hx) y' (mem_del.mpr hy) hxy]
  refine ⟨c, hcb, hRb τ hτ.1 hRτ, hRb σ hσ.1 hRσ, ?_⟩
  intro F hF hR
  have hgF : g ∈ F := by
    obtain ⟨x, hx, hxc⟩ := all_colors hF hcb hR D (by omega)
    by_contra hgF
    have hxg : x ≠ g := fun e => hgF (by rw [← e]; exact hx)
    have := hcol x (hF.lt hx) hxg
    omega
  have hG := gale_del_mem hF hgF hg
  have hR' := rb_del hR hc
  rcases huniq _ hG hR' with h | h
  · left; exact del_inj_mem hgF hgτ h
  · right; exact del_inj_mem hgF hgσ h

/-- Peeling two adjacent shared vertices, with two fresh colours. -/
theorem valid_peel2 {n D v : ℕ} {τ σ : Finset ℕ} {c' : ℕ → ℕ}
    (hτ : Gale (n + 2) (D + 2) τ) (hσ : Gale (n + 2) (D + 2) σ)
    (hvτ : v ∈ τ) (hvτ' : v + 1 ∈ τ) (hvσ : v ∈ σ) (hvσ' : v + 1 ∈ σ)
    (hv : Valid n D (del v (del v τ)) (del v (del v σ)) c') :
    ∃ c, Valid (n + 2) (D + 2) τ σ c := by
  obtain ⟨hlt, hRτ, hRσ, huniq⟩ := hv
  have hvn : v ≤ n := by have := hτ.lt hvτ'; omega
  obtain ⟨c1, hc1, hc1v⟩ := exists_lift v (D + 1) c'
  obtain ⟨c, hc, hcv⟩ := exists_lift v D c1
  have hcv' : c (v + 1) = D + 1 := by rw [← up_of_ge (le_refl v), hc, hc1v]
  have hcc : ∀ x, c (up v (up v x)) = c' x := by intro x; rw [hc, hc1]
  have hex : ∀ y, y ≠ v → y ≠ v + 1 → ∃ x, up v (up v x) = y := by
    intro y h1 h2
    obtain ⟨x1, rfl⟩ := exists_up h1
    have : x1 ≠ v := by intro e; apply h2; rw [e, up_of_ge le_rfl]
    obtain ⟨x, rfl⟩ := exists_up this
    exact ⟨x, rfl⟩
  have hcol : ∀ y, y < n + 2 → y ≠ v → y ≠ v + 1 → c y < D := by
    intro y hy h1 h2
    obtain ⟨x, rfl⟩ := hex y h1 h2
    rw [hcc]
    exact hlt x (lt_of_up (lt_of_up hy (Nat.le_succ_of_le hvn)) hvn)
  have hcb : ∀ y, y < n + 2 → c y < D + 2 := by
    intro y hy
    by_cases h1 : y = v
    · rw [h1, hcv]; omega
    · by_cases h2 : y = v + 1
      · rw [h2, hcv']; omega
      · have := hcol y hy h1 h2; omega
  have hRb : ∀ F : Finset ℕ, (∀ x ∈ F, x < n + 2) → Rb c' (del v (del v F)) → Rb c F := by
    intro F hF hR x hx y hy hxy
    have cls : ∀ w, w ∈ F → (w = v ∧ c w = D) ∨ (w = v + 1 ∧ c w = D + 1) ∨
        (c w < D ∧ ∃ w', up v (up v w') = w) := by
      intro w hw
      by_cases h1 : w = v
      · left; exact ⟨h1, by rw [h1, hcv]⟩
      · by_cases h2 : w = v + 1
        · right; left; exact ⟨h2, by rw [h2, hcv']⟩
        · right; right; exact ⟨hcol w (hF w hw) h1 h2, hex w h1 h2⟩
    rcases cls x hx with ⟨e1, k1⟩ | ⟨e1, k1⟩ | ⟨k1, x', e1⟩ <;>
      rcases cls y hy with ⟨e2, k2⟩ | ⟨e2, k2⟩ | ⟨k2, y', e2⟩
    · rw [e1, e2]
    · omega
    · omega
    · omega
    · rw [e1, e2]
    · omega
    · omega
    · omega
    · subst e1
      subst e2
      rw [hcc, hcc] at hxy
      rw [hR x' (by rw [mem_del, mem_del]; exact hx) y' (by rw [mem_del, mem_del]; exact hy) hxy]
  refine ⟨c, hcb, hRb τ hτ.1 hRτ, hRb σ hσ.1 hRσ, ?_⟩
  intro F hF hR
  have hvF : v ∈ F := by
    obtain ⟨x, hx, hxc⟩ := all_colors hF hcb hR D (by omega)
    by_contra hvF
    have h1 : x ≠ v := fun e => hvF (by rw [← e]; exact hx)
    by_cases h2 : x = v + 1
    · rw [h2, hcv'] at hxc; omega
    · have := hcol x (hF.lt hx) h1 h2; omega
  have hvF' : v + 1 ∈ F := by
    obtain ⟨x, hx, hxc⟩ := all_colors hF hcb hR (D + 1) (by omega)
    by_contra hvF'
    have h2 : x ≠ v + 1 := fun e => hvF' (by rw [← e]; exact hx)
    by_cases h1 : x = v
    · rw [h1, hcv] at hxc; omega
    · have := hcol x (hF.lt hx) h1 h2; omega
  have hG := gale_del_two hF hvF hvF'
  have hR' : Rb c' (del v (del v F)) := rb_del (rb_del hR hc) hc1
  have hm : ∀ G : Finset ℕ, v + 1 ∈ G → v ∈ del v G := by
    intro G h; rw [mem_del, up_of_ge le_rfl]; exact h
  rcases huniq _ hG hR' with h | h
  · left; exact del_inj_mem hvF hvτ (del_inj_mem (hm F hvF') (hm τ hvτ') h)
  · right; exact del_inj_mem hvF hvσ (del_inj_mem (hm F hvF') (hm σ hvσ') h)

/-- **Lemma C** (contracting a monochromatic edge between a `τ`-only and a `σ`-only vertex). -/
theorem valid_contract {m D j : ℕ} {τ σ : Finset ℕ} {c' : ℕ → ℕ} (hjm : j < m)
    (hv : Valid (m + 1) D (ins (j + 1) τ) (ins j σ) c') (hcj : c' j = c' (j + 1))
    (hjτ : j ∈ τ) (hjσ : j ∈ σ) : Valid m D τ σ (fun x => c' (up j x)) := by
  obtain ⟨hlt, hRτ, hRσ, huniq⟩ := hv
  have hc2 : ∀ x, c' (up (j + 1) x) = c' (up j x) := by
    intro x
    rcases Nat.lt_trichotomy x j with h | h | h
    · rw [up_of_lt (by omega), up_of_lt h]
    · rw [h, up_of_lt (by omega), up_of_ge le_rfl]; exact hcj
    · rw [up_of_ge (by omega), up_of_ge (by omega)]
  have hjτ' : j ∈ ins (j + 1) τ := by
    have e : up (j + 1) j = j := up_of_lt (by omega)
    have h := (up_mem_ins (g := j + 1) (x := j) (F := τ)).mpr hjτ
    rwa [e] at h
  have hjσ' : j + 1 ∈ ins j σ := by
    have e : up j j = j + 1 := up_of_ge le_rfl
    have h := (up_mem_ins (g := j) (x := j) (F := σ)).mpr hjσ
    rwa [e] at h
  refine ⟨fun x hx => hlt _ (up_lt hx), ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    apply up_inj (j + 1)
    apply hRτ _ (up_mem_ins.mpr hx) _ (up_mem_ins.mpr hy)
    rw [hc2, hc2]; exact hxy
  · intro x hx y hy hxy
    apply up_inj j
    exact hRσ _ (up_mem_ins.mpr hx) _ (up_mem_ins.mpr hy) hxy
  · intro F hF hR
    have hR1 : Rb c' (ins (j + 1) F) := rb_ins hR hc2
    have hR2 : Rb c' (ins j F) := rb_ins hR (fun _ => rfl)
    have use1 : Gale (m + 1) D (ins (j + 1) F) → F = τ ∨ F = σ := by
      intro hG
      rcases huniq _ hG hR1 with h | h
      · left; exact ins_inj _ h
      · exfalso
        have := not_mem_ins (j + 1) F
        rw [h] at this; exact this hjσ'
    have use2 : Gale (m + 1) D (ins j F) → F = τ ∨ F = σ := by
      intro hG
      rcases huniq _ hG hR2 with h | h
      · exfalso
        have := not_mem_ins j F
        rw [h] at this; exact this hjτ'
      · right; exact ins_inj _ h
    by_cases hall : ∃ z0, z0 < m ∧ z0 ∉ F
    · obtain ⟨z0, hz0, hz0F⟩ := hall
      by_cases hp : cnt F j % 2 = cnt F z0 % 2
      · apply use2
        apply gale_ins hF.1 hF.2.1 (by omega)
        intro z hz hzF
        rw [hp]; exact hF.par hz hz0 hzF hz0F
      · apply use1
        apply gale_ins hF.1 hF.2.1 (by omega)
        intro z hz hzF
        rw [hF.par hz hz0 hzF hz0F]
        by_cases hjF : j ∈ F
        · rw [cnt_succ_mem hjF]; omega
        · exact absurd (hF.par hjm hz0 hjF hz0F) hp
    · apply use1
      apply gale_ins hF.1 hF.2.1 (by omega)
      intro z hz hzF
      exact absurd ⟨z, hz, hzF⟩ hall

end KSS2301

end

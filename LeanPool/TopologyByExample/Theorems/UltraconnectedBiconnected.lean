/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.BiconnectedSmallNormal
public import LeanPool.TopologyByExample.Theorems.DispersionPoint
public import LeanPool.TopologyByExample.Theorems.GridProperties

/-!
# Finiteness and complete normality of dispersion-free ultraconnected biconnected spaces

Every ultraconnected biconnected space without a dispersion point has at most three points,
and is therefore finite and completely normal.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X]

/-- If `Y` is preconnected and `Y \ {q}` splits into two separated sets `U` and `V`
that are closed in `Y \ {q}`, then `insert q U` is preconnected. -/
private theorem isPreconnected_insert_of_clopen_compl_singleton {Y U V : Set X} {q : X}
    (hY : IsPreconnected Y) (hq : q ∈ Y)
    (hUsub : U ⊆ Y \ {q}) (hVsub : V ⊆ Y \ {q})
    (hUcl : ∀ x ∈ Y \ {q}, x ∈ closure U → x ∈ U)
    (hVcl : ∀ x ∈ Y \ {q}, x ∈ closure V → x ∈ V)
    (hdis : Disjoint U V) (hcov : U ∪ V = Y \ {q}) :
    IsPreconnected (insert q U) := by
  intro A B hA hB hsub hA_ne hB_ne
  have hqAB : q ∈ A ∨ q ∈ B := hsub (mem_insert q U)
  have main : ∀ {A' B' : Set X}, IsOpen A' → IsOpen B' → insert q U ⊆ A' ∪ B' →
      q ∈ A' → ((insert q U) ∩ B').Nonempty → ((insert q U) ∩ (A' ∩ B')).Nonempty := by
    intro A' B' hA' hB' hsub' hqA' hB'_ne
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hclF : closure (U ∩ B') ∩ Y ⊆ U ∩ B' := by
      intro x ⟨hxcl, hxY⟩
      have hx_notA' : x ∉ A' := by
        intro hxA'
        obtain ⟨z, hzA', hzU, hzB'⟩ := mem_closure_iff.mp hxcl A' hA' hxA'
        exact (Set.eq_empty_iff_forall_notMem.mp hemp) z ⟨Or.inr hzU, hzA', hzB'⟩
      have hxq : x ≠ q := fun h ↦ hx_notA' (h ▸ hqA')
      have hxU : x ∈ U := hUcl x ⟨hxY, hxq⟩ (closure_mono inter_subset_left hxcl)
      have hxB' : x ∈ B' := (hsub' (Or.inr hxU)).resolve_left hx_notA'
      exact ⟨hxU, hxB'⟩
    let W1 : Set X := B' ∩ (closure V)ᶜ
    let W2 : Set X := (closure (U ∩ B'))ᶜ
    have hW1 : IsOpen W1 := hB'.inter isClosed_closure.isOpen_compl
    have hW2 : IsOpen W2 := isClosed_closure.isOpen_compl
    have hYcov : Y ⊆ W1 ∪ W2 := by
      intro x hxY
      by_cases hx : x ∈ closure (U ∩ B')
      · left
        have ⟨hxU, hxB'⟩ := hclF ⟨hx, hxY⟩
        refine ⟨hxB', fun hxVcl ↦ ?_⟩
        have hxV : x ∈ V := hVcl x (hUsub hxU) hxVcl
        exact Set.disjoint_left.mp hdis hxU hxV
      · exact Or.inr hx
    have hYW1 : (Y ∩ W1).Nonempty := by
      obtain ⟨z, hzins, hzB'⟩ := hB'_ne
      have hzq : z ≠ q := fun h ↦
        (Set.eq_empty_iff_forall_notMem.mp hemp) z ⟨hzins, h ▸ hqA', hzB'⟩
      have hzU : z ∈ U := by
        rcases hzins with rfl | hzU
        · exact (hzq rfl).elim
        · exact hzU
      have hzVcl : z ∉ closure V := fun hzVcl ↦
        Set.disjoint_left.mp hdis hzU (hVcl z (hUsub hzU) hzVcl)
      exact ⟨z, (hUsub hzU).1, hzB', hzVcl⟩
    have hYW2 : (Y ∩ W2).Nonempty := by
      refine ⟨q, hq, fun hqcl ↦ ?_⟩
      have ⟨hqU, _⟩ := hclF ⟨hqcl, hq⟩
      exact (hUsub hqU).2 rfl
    obtain ⟨w, hwY, ⟨hwB', hwVcl⟩, hw_notcl⟩ := hY W1 W2 hW1 hW2 hYcov hYW1 hYW2
    have hw_notUB' : w ∉ U ∩ B' := fun h ↦ hw_notcl (subset_closure h)
    have hw_notU : w ∉ U := fun h ↦ hw_notUB' ⟨h, hwB'⟩
    have hwq : w ≠ q := fun h ↦
      (Set.eq_empty_iff_forall_notMem.mp hemp) w ⟨h ▸ mem_insert q U, h ▸ hqA', hwB'⟩
    have hwV : w ∈ V := by
      have : w ∈ U ∪ V := hcov.symm ▸ ⟨hwY, hwq⟩
      exact this.resolve_left hw_notU
    exact hwVcl (subset_closure hwV)
  rcases hqAB with hqA | hqB
  · exact main hA hB hsub hqA hB_ne
  · obtain ⟨w, hw, hwB, hwA⟩ := main hB hA (by simpa [union_comm] using hsub) hqB hA_ne
    exact ⟨w, hw, hwA, hwB⟩

/-- Every nonempty T₀ ultraconnected biconnected space with at least four points has a
dispersion point. -/
theorem hasDispersionPoint_of_ultraconnected_biconnected_of_four
    [Nonempty X] [T0Space X] [UltraconnectedSpace X] [BiconnectedSpace X]
    (hfour : ∀ a b c : X, ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c) : HasDispersionPoint X := by
  classical
  by_cases htop : ∃ p : X, ∀ x : X, p ∈ closure ({x} : Set X)
  · obtain ⟨p, hp⟩ := htop
    refine ⟨p, ?_⟩
    have hconn_of_mem : ∀ S : Set X, p ∈ S → IsPreconnected S := by
      intro S hpS U V hU hV hsub ⟨x, hxS, hxU⟩ ⟨y, hyS, hyV⟩
      rcases hsub hpS with hpU | hpV
      · obtain ⟨w, hwU, hwy⟩ := mem_closure_iff.mp (hp y) U hU hpU
        rw [mem_singleton_iff.mp hwy] at hwU
        exact ⟨y, hyS, hwU, hyV⟩
      · obtain ⟨w, hwV, hwx⟩ := mem_closure_iff.mp (hp x) V hV hpV
        rw [mem_singleton_iff.mp hwx] at hwV
        exact ⟨x, hxS, hxU, hwV⟩
    intro C hCsub hCconn
    by_contra hCns
    have hCeq : C = ({p}ᶜ : Set X) := by
      apply Set.Subset.antisymm hCsub
      intro x hx
      by_contra hxC
      have hDc : IsPreconnected Cᶜ := hconn_of_mem Cᶜ (fun hpC ↦ hCsub hpC rfl)
      rcases BiconnectedSpace.subsingleton_or_subsingleton hCconn hDc
        disjoint_compl_right with h | h
      · exact hCns h
      · exact hx (h hxC (fun hpC ↦ hCsub hpC rfl))
    let Y : Set X := {p}ᶜ
    have hYconn : IsPreconnected Y := by simpa only [Y, ← hCeq] using hCconn
    have hYmin : ∀ S ⊆ Y, IsPreconnected S → ¬S.Subsingleton → S = Y := by
      intro S hSY hSc hSn
      apply Set.Subset.antisymm hSY
      intro x hx
      by_contra hxS
      have hDc : IsPreconnected Sᶜ := hconn_of_mem Sᶜ (fun hpS ↦ hSY hpS rfl)
      rcases BiconnectedSpace.subsingleton_or_subsingleton hSc hDc
        disjoint_compl_right with h | h
      · exact hSn h
      · exact hx (h hxS (fun hpS ↦ hSY hpS rfl))
    obtain ⟨q, hqp, -, -⟩ := hfour p p p
    have hqY : q ∈ Y := hqp
    have hYq_ns : ¬(Y \ {q}).Subsingleton := by
      intro hsub
      obtain ⟨r, hrp, hrq, -⟩ := hfour p q q
      obtain ⟨s, hsp, hsq, hsr⟩ := hfour p q r
      exact hsr (hsub ⟨hsp, hsq⟩ ⟨hrp, hrq⟩)
    have hYq_nc : ¬IsPreconnected (Y \ {q}) := by
      intro hc
      have heq := hYmin (Y \ {q}) sdiff_subset hc hYq_ns
      have : q ∈ Y \ {q} := heq.symm ▸ hqY
      exact this.2 rfl
    unfold IsPreconnected at hYq_nc
    push Not at hYq_nc
    obtain ⟨A, B, hA, hB, hABcov, ⟨u, huYq, huA⟩, ⟨v, hvYq, hvB⟩, hABdis⟩ := hYq_nc
    let U : Set X := (Y \ {q}) ∩ A
    let V : Set X := (Y \ {q}) ∩ B
    have hdis : Disjoint U V := by
      rw [Set.disjoint_left]
      intro x hxU hxV
      exact (Set.eq_empty_iff_forall_notMem.mp hABdis) x ⟨hxU.1, hxU.2, hxV.2⟩
    have hcov : U ∪ V = Y \ {q} := by
      ext x
      simp only [U, V, mem_union, mem_inter_iff]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hx
        rcases hABcov hx with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
    have hUcl : ∀ x ∈ Y \ {q}, x ∈ closure U → x ∈ U := by
      intro x hxYq hxcl
      rcases hABcov hxYq with hxA | hxB
      · exact ⟨hxYq, hxA⟩
      · obtain ⟨w, hwB, hwU⟩ := mem_closure_iff.mp hxcl B hB hxB
        exact False.elim ((Set.eq_empty_iff_forall_notMem.mp hABdis) w ⟨hwU.1, hwU.2, hwB⟩)
    have hVcl : ∀ x ∈ Y \ {q}, x ∈ closure V → x ∈ V := by
      intro x hxYq hxcl
      rcases hABcov hxYq with hxA | hxB
      · obtain ⟨w, hwA, hwV⟩ := mem_closure_iff.mp hxcl A hA hxA
        exact False.elim ((Set.eq_empty_iff_forall_notMem.mp hABdis) w ⟨hwV.1, hwA, hwV.2⟩)
      · exact ⟨hxYq, hxB⟩
    have hins_conn : IsPreconnected (insert q U) :=
      isPreconnected_insert_of_clopen_compl_singleton hYconn hqY inter_subset_left
        inter_subset_left hUcl hVcl hdis hcov
    have hins_sub : insert q U ⊆ Y := insert_subset hqY (inter_subset_left.trans sdiff_subset)
    have hins_ns : ¬(insert q U).Subsingleton := by
      intro hs
      exact huYq.2 (hs (Or.inr ⟨huYq, huA⟩) (mem_insert q U))
    have heq := hYmin (insert q U) hins_sub hins_conn hins_ns
    have hv_in : v ∈ insert q U := heq.symm ▸ hvYq.1
    rcases hv_in with hvq | hvU
    · exact hvYq.2 hvq
    · exact (Set.eq_empty_iff_forall_notMem.mp hABdis) v ⟨hvYq, hvU.2, hvB⟩
  · push Not at htop
    -- Every point has a strictly larger specialization.
    have hstrict : ∀ x : X, ∃ z : X, z ≠ x ∧ x ⤳ z := by
      intro x
      obtain ⟨y, hy⟩ := htop x
      obtain ⟨z, hzx, hzy⟩ := UltraconnectedSpace.closure_inter_closure_nonempty x y
      have hne : z ≠ x := fun h ↦ hy (h ▸ hzy)
      exact ⟨z, hne, specializes_iff_mem_closure.mpr hzx⟩
    obtain ⟨a₀⟩ := ‹Nonempty X›
    obtain ⟨a₁, ha₁_ne, ha₀₁⟩ := hstrict a₀
    let A : Set X := {a₀, a₁}
    let B : Set X := Aᶜ
    have hA_conn : IsPreconnected A :=
      (isPreconnected_singleton (x := a₀)).subset_closure (by simp [A])
        (insert_subset (subset_closure (by simp))
          (singleton_subset_iff.mpr (specializes_iff_mem_closure.mp ha₀₁)))
    have hA_ns : ¬A.Subsingleton := fun hs ↦ ha₁_ne (hs (by simp [A]) (by simp [A]))
    have hB_conn : IsPreconnected B := by
      intro U V hU hV hcov ⟨u, huB, huU⟩ ⟨v, hvB, hvV⟩
      obtain ⟨w₁, hw₁u, hw₁v⟩ := UltraconnectedSpace.closure_inter_closure_nonempty u v
      obtain ⟨w₂, hw₂w₁, hw₂a₁⟩ := UltraconnectedSpace.closure_inter_closure_nonempty w₁ a₁
      obtain ⟨z, hzw₂_ne, hw₂z⟩ := hstrict w₂
      have hu_w₁ : u ⤳ w₁ := specializes_iff_mem_closure.mpr hw₁u
      have hv_w₁ : v ⤳ w₁ := specializes_iff_mem_closure.mpr hw₁v
      have hw₁_w₂ : w₁ ⤳ w₂ := specializes_iff_mem_closure.mpr hw₂w₁
      have ha₁_w₂ : a₁ ⤳ w₂ := specializes_iff_mem_closure.mpr hw₂a₁
      have huz : u ⤳ z := (hu_w₁.trans hw₁_w₂).trans hw₂z
      have hvz : v ⤳ z := (hv_w₁.trans hw₁_w₂).trans hw₂z
      have hza₀ : z ≠ a₀ := by
        intro h
        subst h
        have ha₁z : a₁ ⤳ z := ha₁_w₂.trans hw₂z
        exact ha₁_ne (ha₁z.antisymm ha₀₁).eq
      have hza₁ : z ≠ a₁ := by
        intro h
        subst h
        exact hzw₂_ne (hw₂z.antisymm ha₁_w₂).symm.eq
      have hzB : z ∈ B := by
        simp only [B, A, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨hza₀, hza₁⟩
      rcases hcov hzB with hzU | hzV
      · exact ⟨v, hvB, hvz.mem_open hU hzU, hvV⟩
      · exact ⟨u, huB, huU, huz.mem_open hV hzV⟩
    have hB_ns : ¬B.Subsingleton := by
      intro hs
      obtain ⟨c, hca₀, hca₁, -⟩ := hfour a₀ a₁ a₁
      obtain ⟨d, hda₀, hda₁, hdc⟩ := hfour a₀ a₁ c
      have hcB : c ∈ B := by simp [B, A, hca₀, hca₁]
      have hdB : d ∈ B := by simp [B, A, hda₀, hda₁]
      exact hdc (hs hdB hcB)
    exact False.elim ((BiconnectedSpace.subsingleton_or_subsingleton hA_conn hB_conn
      disjoint_compl_right).elim hA_ns hB_ns)

/-- A nonempty ultraconnected biconnected space with no dispersion point is covered by at most
three points. -/
theorem exists_three_cover_of_ultraconnected_biconnected_not_dispersion
    [Nonempty X] [UltraconnectedSpace X] [BiconnectedSpace X]
    (hdisp : ¬HasDispersionPoint X) :
    ∃ a b c : X, ∀ d, d = a ∨ d = b ∨ d = c := by
  by_cases ht0 : T0Space X
  · have hf : ¬∀ a b c : X, ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c :=
      fun hf ↦ hdisp (hasDispersionPoint_of_ultraconnected_biconnected_of_four hf)
    push Not at hf
    obtain ⟨a, b, c, hc⟩ := hf
    exact ⟨a, b, c, fun d ↦ by simpa only [or_iff_not_imp_left] using hc d⟩
  · exact BiconnectedSpace.exists_three_cover_of_not_t0 ht0

/-- Every ultraconnected biconnected space without a dispersion point is finite. -/
theorem finite_of_ultraconnected_biconnected_not_dispersion
    [UltraconnectedSpace X] [BiconnectedSpace X] (hdisp : ¬HasDispersionPoint X) :
    Finite X := by
  rcases isEmpty_or_nonempty X with _ | _
  · infer_instance
  · obtain ⟨a, b, c, hcov⟩ :=
      exists_three_cover_of_ultraconnected_biconnected_not_dispersion hdisp
    have huniv : (univ : Set X) ⊆ ({a, b, c} : Set X) := fun d _ ↦ by
      rcases hcov d with rfl | rfl | rfl <;> simp
    exact finite_univ_iff.mp (((finite_singleton c).insert b |>.insert a).subset huniv)

/-- Every ultraconnected biconnected space without a dispersion point is completely normal. -/
theorem completelyNormalSpace_of_ultraconnected_biconnected_not_dispersion
    [UltraconnectedSpace X] [BiconnectedSpace X] (hdisp : ¬HasDispersionPoint X) :
    CompletelyNormalSpace X := by
  by_cases ht0 : T0Space X
  · refine ⟨fun s t hst hts ↦ ?_⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact separatedNhds_iff_disjoint.mp
        ⟨∅, univ, isOpen_empty, isOpen_univ, subset_rfl, subset_univ _, empty_disjoint _⟩
    rcases t.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · exact separatedNhds_iff_disjoint.mp
        ⟨univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, subset_rfl, disjoint_empty _⟩
    have : Nonempty X := ⟨x⟩
    obtain ⟨a, b, c, hcov⟩ :=
      exists_three_cover_of_ultraconnected_biconnected_not_dispersion hdisp
    obtain ⟨z, hzx, hzy⟩ := UltraconnectedSpace.closure_inter_closure_nonempty x y
    have hzx_s : z ∈ closure s := closure_mono (singleton_subset_iff.mpr hx) hzx
    have hzy_t : z ∈ closure t := closure_mono (singleton_subset_iff.mpr hy) hzy
    have hne_xy : x ≠ y := fun h ↦ Set.disjoint_left.mp hst (subset_closure hx) (h ▸ hy)
    have hne_zx : z ≠ x := fun h ↦ Set.disjoint_left.mp hts hx (h ▸ hzy_t)
    have hne_zy : z ≠ y := fun h ↦ Set.disjoint_left.mp hst hzx_s (h ▸ hy)
    -- Since `x, y, z` are three distinct points and `X` is covered by `{a, b, c}`, `X = {x, y, z}`.
    have hxyz : ∀ w : X, w = x ∨ w = y ∨ w = z := by
      intro w
      have h1 := hcov x; have h2 := hcov y; have h3 := hcov z; have h4 := hcov w
      grind
    -- Then `z` is a dispersion point: `{z}ᶜ = {x, y}` is discrete, hence totally disconnected!
    exfalso
    apply hdisp
    refine ⟨z, ?_⟩
    intro C hCsub hCconn
    by_contra hCns
    obtain ⟨u, huC, v, hvC, huv⟩ := Set.not_subsingleton_iff.mp hCns
    have hu_xy : u = x ∨ u = y := by
      rcases hxyz u with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hCsub huC rfl).elim
    have hv_xy : v = x ∨ v = y := by
      rcases hxyz v with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hCsub hvC rfl).elim
    have hxC : x ∈ C := by rcases hu_xy with rfl | rfl <;> rcases hv_xy with rfl | rfl <;> tauto
    have hyC : y ∈ C := by rcases hu_xy with rfl | rfl <;> rcases hv_xy with rfl | rfl <;> tauto
    have hU : IsOpen (closure ({y} : Set X))ᶜ := isClosed_closure.isOpen_compl
    have hV : IsOpen (closure ({x} : Set X))ᶜ := isClosed_closure.isOpen_compl
    have hxU : x ∈ (closure ({y} : Set X))ᶜ := fun h ↦
      Set.disjoint_left.mp hts hx (closure_mono (singleton_subset_iff.mpr hy) h)
    have hyV : y ∈ (closure ({x} : Set X))ᶜ := fun h ↦
      Set.disjoint_left.mp hst (closure_mono (singleton_subset_iff.mpr hx) h) hy
    have hCcov : C ⊆ (closure ({y} : Set X))ᶜ ∪ (closure ({x} : Set X))ᶜ := by
      intro w hwC
      rcases hxyz w with rfl | rfl | rfl
      · exact Or.inl hxU
      · exact Or.inr hyV
      · exact (hCsub hwC rfl).elim
    obtain ⟨w, hwC, hwU, hwV⟩ := hCconn _ _ hU hV hCcov ⟨x, hxC, hxU⟩ ⟨y, hyC, hyV⟩
    rcases hxyz w with rfl | rfl | rfl
    · exact hwV (subset_closure rfl)
    · exact hwU (subset_closure rfl)
    · exact hCsub hwC rfl
  · exact completelyNormalSpace_of_biconnected_not_t0 ht0

end TopologyByExample

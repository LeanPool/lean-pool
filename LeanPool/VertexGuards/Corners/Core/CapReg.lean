/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.CapRest

/-! # The new complex: its triangles, links, walls, and its weight

The first part of Lemma 10.1. `CapG S X x o y` says that `x` and `y` are the two sides of `X`
at the links to the rest, and that `o` is a third dart of `X`. This holds for `S` and for every
`T` that is
reached by flips outside `X`. So everything here can be used for `S.capReg` and for `T.capReg`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

/-- what is needed for the gluing of `E` to the rest -/
structure CapG {D V : Type} [DecidableEq D] (S : Reg D V) (X : Finset D) (x o y : D) : Prop where
  h : S.Glued
  ts : S.TSet X
  ex : S.exits X = {x, y}
  ne : x ≠ y
  at_p : S.dst y = S.org x
  oX : o ∈ X
  ox : o ≠ x
  oy : o ≠ y

variable {D V : Type} [DecidableEq D] {r : Rule V} {S T : Reg D V} {d x y o z : D} {k : ℕ}
  {X : Finset D} {κ : Gate D} {c₁ c₂ v : V} {α β γ : ℝ} {G : Finset V}

namespace CapG
variable (P : S.CapG X x o y)
include P

theorem x_mem : x ∈ X ∧ S.Link x ∧ S.lk x ∈ S.A \ X := by
  have h1 := mem_exits.1 (show x ∈ S.exits X by rw [P.ex]; exact Finset.mem_insert_self _ _)
  exact ⟨h1.1, h1.2.1, Finset.mem_sdiff.2 ⟨h1.2.1.2.1, h1.2.2⟩⟩

theorem y_mem : y ∈ X ∧ S.Link y ∧ S.lk y ∈ S.A \ X := by
  have h1 := mem_exits.1 (show y ∈ S.exits X by
    rw [P.ex]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  exact ⟨h1.1, h1.2.1, Finset.mem_sdiff.2 ⟨h1.2.1.2.1, h1.2.2⟩⟩

theorem exit_cases (h1 : z ∈ X) (h2 : S.Link z) (h3 : S.lk z ∉ X) : z = x ∨ z = y := by
  have h4 : z ∈ S.exits X := mem_exits.2 ⟨h1, h2, h3⟩
  rw [P.ex] at h4
  simpa using h4

omit P in
theorem mem_A : z ∈ (S.capReg X x o y α β γ).A ↔ z ∈ S.A \ X ∨ z = x ∨ z = o ∨ z = y := by
  change z ∈ (S.A \ X) ∪ {x, o, y} ↔ _
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]

omit P in
theorem R_sub : S.A \ X ⊆ (S.capReg X x o y α β γ).A := Finset.subset_union_left

theorem A_sub : (S.capReg X x o y α β γ).A ⊆ S.A := by
  intro z hz
  rcases mem_A.1 hz with h1 | rfl | rfl | rfl
  · exact (Finset.mem_sdiff.1 h1).1
  · exact P.ts.1 P.x_mem.1
  · exact P.ts.1 P.oX
  · exact P.ts.1 P.y_mem.1

theorem ne_R (hz : z ∉ X) : z ≠ x ∧ z ≠ o ∧ z ≠ y :=
  ⟨fun e => hz (e ▸ P.x_mem.1), fun e => hz (e ▸ P.oX), fun e => hz (e ▸ P.y_mem.1)⟩

omit P in
theorem nx_x : (S.capReg X x o y α β γ).nx x = o := ite_eq_left rfl

theorem nx_o : (S.capReg X x o y α β γ).nx o = y := by
  change (if o = x then o else if o = o then y else if o = y then x else S.nx o) = y
  rw [ite_eq_right P.ox, ite_eq_left rfl]

theorem nx_y : (S.capReg X x o y α β γ).nx y = x := by
  change (if y = x then o else if y = o then y else if y = y then x else S.nx y) = x
  rw [ite_eq_right P.ne.symm, ite_eq_right P.oy.symm, ite_eq_left rfl]

theorem org_x : (S.capReg X x o y α β γ).org x = S.org x := ite_eq_right P.ox.symm
omit P in
theorem org_o : (S.capReg X x o y α β γ).org o = S.dst x := ite_eq_left rfl
theorem org_y : (S.capReg X x o y α β γ).org y = S.org y := ite_eq_right P.oy.symm

omit P in
theorem ang_x : (S.capReg X x o y α β γ).ang x = α := ite_eq_left rfl
theorem ang_o : (S.capReg X x o y α β γ).ang o = β := by
  change (if o = x then α else if o = o then β else if o = y then γ else S.ang o) = β
  rw [ite_eq_right P.ox, ite_eq_left rfl]
theorem ang_y : (S.capReg X x o y α β γ).ang y = γ := by
  change (if y = x then α else if y = o then β else if y = y then γ else S.ang y) = γ
  rw [ite_eq_right P.ne.symm, ite_eq_right P.oy.symm, ite_eq_left rfl]

omit P in
theorem dm_o : (S.capReg X x o y α β γ).dm o = 1 := ite_eq_left rfl
theorem dm_x : (S.capReg X x o y α β γ).dm x = 0 := by
  change (if x = o then 1 else if x = x ∨ x = y then 0 else S.dm x) = 0
  rw [ite_eq_right P.ox.symm, ite_eq_left (Or.inl rfl)]
theorem dm_y : (S.capReg X x o y α β γ).dm y = 0 := by
  change (if y = o then 1 else if y = x ∨ y = y then 0 else S.dm y) = 0
  rw [ite_eq_right P.oy.symm, ite_eq_left (Or.inr rfl)]
omit P in
theorem am_E (hz : z = x ∨ z = o ∨ z = y) : (S.capReg X x o y α β γ).am z = 0 := ite_eq_left hz

/-- in the rest nothing is changed -/
theorem same : Same (S.A \ X) S (S.capReg X x o y α β γ) := by
  have key : ∀ z ∈ S.A \ X, z ≠ x ∧ z ≠ o ∧ z ≠ y := fun z hz => P.ne_R (Finset.mem_sdiff.1 hz).2
  constructor <;> intro z hz <;> obtain ⟨h1, h2, h3⟩ := key z hz
  · change (if z = x then o else if z = o then y else if z = y then x else S.nx z) = _
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
  · rfl
  · exact ite_eq_right h2
  · change (if z = x then α else if z = o then β else if z = y then γ else S.ang z) = _
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
  · change (if z = o then 1 else if z = x ∨ z = y then 0 else S.dm z) = _
    rw [ite_eq_right h2, ite_eq_right (by tauto)]
  · change (if z = x ∨ z = o ∨ z = y then 0 else S.am z) = _
    rw [ite_eq_right (by tauto)]

theorem tR : S.TSet (S.A \ X) := P.ts.compl P.h

theorem link_iff : (S.capReg X x o y α β γ).Link z ↔ S.Link z ∧ (z ∈ S.A \ X ∨ z = x ∨ z = y) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 : S.Link z := ⟨P.A_sub h1, P.A_sub h2, h3⟩
    refine ⟨h4, ?_⟩
    rcases mem_A.1 h1 with h5 | rfl | rfl | rfl
    · exact Or.inl h5
    · exact Or.inr (Or.inl rfl)
    · exfalso
      have h5 : S.lk z ∈ X := by
        by_contra hc
        rcases P.exit_cases P.oX h4 hc with e | e
        · exact P.ox e
        · exact P.oy e
      have h6 : S.lk (S.lk z) = z := P.h.lk2 _ h4.1
      rcases mem_A.1 h2 with h7 | h7 | h7 | h7
      · exact (Finset.mem_sdiff.1 h7).2 h5
      · have h7 : S.lk z = x := h7
        rw [h7] at h6
        exact (Finset.mem_sdiff.1 (h6 ▸ P.x_mem.2.2)).2 P.oX
      · exact h3 h7
      · have h7 : S.lk z = y := h7
        rw [h7] at h6
        exact (Finset.mem_sdiff.1 (h6 ▸ P.y_mem.2.2)).2 P.oX
    · exact Or.inr (Or.inr rfl)
  · rintro ⟨h1, h2⟩
    have h3 : S.lk z ∈ (S.capReg X x o y α β γ).A := by
      rcases h2 with h2 | rfl | rfl
      · by_cases h4 : S.lk z ∈ X
        · have h5 := P.exit_cases h4 (h1.symm P.h) (by
            rw [P.h.lk2 _ h1.1]
            exact (Finset.mem_sdiff.1 h2).2)
          exact mem_A.2 (Or.inr (h5.imp id Or.inr))
        · exact R_sub (Finset.mem_sdiff.2 ⟨h1.2.1, h4⟩)
      · exact R_sub P.x_mem.2.2
      · exact R_sub P.y_mem.2.2
    refine ⟨?_, h3, h1.2.2⟩
    rcases h2 with h2 | h2 | h2
    · exact R_sub h2
    · exact mem_A.2 (Or.inr (Or.inl h2))
    · exact mem_A.2 (Or.inr (Or.inr (Or.inr h2)))

theorem link_R (hz : z ∈ S.A \ X) : (S.capReg X x o y α β γ).Link z ↔ S.Link z := by
  rw [P.link_iff]
  exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, Or.inl hz⟩⟩
theorem link_x : (S.capReg X x o y α β γ).Link x := P.link_iff.2 ⟨P.x_mem.2.1, Or.inr (Or.inl rfl)⟩
theorem link_y : (S.capReg X x o y α β γ).Link y := P.link_iff.2 ⟨P.y_mem.2.1, Or.inr (Or.inr rfl)⟩
theorem not_link_o : ¬ (S.capReg X x o y α β γ).Link o := by
  intro h1
  rcases (P.link_iff.1 h1).2 with h2 | h2 | h2
  · exact (Finset.mem_sdiff.1 h2).2 P.oX
  · exact P.ox h2
  · exact P.oy h2
theorem wall_o : (S.capReg X x o y α β γ).Wall o :=
  ⟨mem_A.2 (Or.inr (Or.inr (Or.inl rfl))), P.not_link_o⟩
theorem wall_R (hz : z ∈ S.A \ X) : (S.capReg X x o y α β γ).Wall z ↔ S.Wall z :=
  ⟨fun h1 => ⟨(Finset.mem_sdiff.1 hz).1, fun h2 => h1.2 ((P.link_R hz).2 h2)⟩,
    fun h1 => ⟨R_sub hz, fun h2 => h1.2 ((P.link_R hz).1 h2)⟩⟩

theorem glued : (S.capReg X x o y α β γ).Glued := by
  have h := P.h
  have tR := P.tR
  have hs := P.same (α := α) (β := β) (γ := γ)
  constructor
  · intro z hz
    rcases mem_A.1 hz with h1 | rfl | rfl | rfl
    · rw [hs.nx z h1]
      exact R_sub (tR.2 z h1)
    · rw [nx_x]
      exact P.wall_o.1
    · rw [P.nx_o]
      exact P.link_y.1
    · rw [P.nx_y]
      exact P.link_x.1
  · intro z hz
    rcases mem_A.1 hz with h1 | rfl | rfl | rfl
    · rw [hs.nx z h1, hs.nx _ (tR.2 z h1), hs.nx _ (tR.2 _ (tR.2 z h1))]
      exact h.nx3 z (tR.1 h1)
    · rw [nx_x, P.nx_o, P.nx_y]
    · rw [P.nx_o, P.nx_y, nx_x]
    · rw [P.nx_y, nx_x, P.nx_o]
  · intro z hz
    rcases mem_A.1 hz with h1 | rfl | rfl | rfl
    · rw [hs.nx z h1]
      exact h.nx1 z (tR.1 h1)
    · rw [nx_x]
      exact P.ox
    · rw [P.nx_o]
      exact P.oy.symm
    · rw [P.nx_y]
      exact P.ne
  · exact fun z hz => h.lk2 z (P.A_sub hz)
  · intro z hl
    obtain ⟨hl', h1⟩ := P.link_iff.1 hl
    have h0 : (S.capReg X x o y α β γ).lk z = S.lk z := rfl
    rcases h1 with h1 | rfl | rfl
    · have e1 : (S.capReg X x o y α β γ).dst z = S.dst z := hs.dst tR.2 h1
      rw [e1, h0, ← h.ends z hl']
      by_cases h4 : S.lk z ∈ X
      · rcases P.exit_cases h4 (hl'.symm h) (by
            rw [h.lk2 _ hl'.1]
            exact (Finset.mem_sdiff.1 h1).2) with e | e
        · rw [e]
          exact P.org_x
        · rw [e]
          exact P.org_y
      · exact hs.org _ (Finset.mem_sdiff.2 ⟨hl'.2.1, h4⟩)
    · rw [h0, hs.org _ P.x_mem.2.2, h.org_lk hl']
      change _ = (S.capReg X z o y α β γ).org ((S.capReg X z o y α β γ).nx z)
      rw [nx_x, org_o]
    · rw [h0, hs.org _ P.y_mem.2.2, h.org_lk hl']
      change _ = (S.capReg X x o z α β γ).org ((S.capReg X x o z α β γ).nx z)
      rw [P.nx_y, P.org_x, P.at_p]
  · intro z hz hd
    rcases mem_A.1 hz with h1 | rfl | rfl | rfl
    · rw [hs.dm z h1] at hd
      exact fun hl => h.dmW z (tR.1 h1) hd ((P.link_R h1).1 hl)
    · rw [P.dm_x] at hd
      omega
    · exact P.not_link_o
    · rw [P.dm_y] at hd
      omega
  · intro z hz hd
    rcases mem_A.1 hz with h1 | h1
    · rw [hs.am z h1] at hd
      exact fun hl => h.amW z (tR.1 h1) hd ((P.link_R h1).1 hl)
    · rw [am_E h1] at hd
      omega

omit P in
theorem dst_x : (S.capReg X x o y α β γ).dst x = S.dst x := by
  change (S.capReg X x o y α β γ).org ((S.capReg X x o y α β γ).nx x) = _
  rw [nx_x, org_o]
theorem dst_o : (S.capReg X x o y α β γ).dst o = S.org y := by
  change (S.capReg X x o y α β γ).org ((S.capReg X x o y α β γ).nx o) = _
  rw [P.nx_o, P.org_y]
theorem dst_y : (S.capReg X x o y α β γ).dst y = S.org x := by
  change (S.capReg X x o y α β γ).org ((S.capReg X x o y α β γ).nx y) = _
  rw [P.nx_y, P.org_x]
theorem pv_x : (S.capReg X x o y α β γ).pv x = y := by
  change (S.capReg X x o y α β γ).nx ((S.capReg X x o y α β γ).nx x) = _
  rw [nx_x, P.nx_o]
theorem pv_o : (S.capReg X x o y α β γ).pv o = x := by
  change (S.capReg X x o y α β γ).nx ((S.capReg X x o y α β γ).nx o) = _
  rw [P.nx_o, P.nx_y]
theorem pv_y : (S.capReg X x o y α β γ).pv y = o := by
  change (S.capReg X x o y α β γ).nx ((S.capReg X x o y α β γ).nx y) = _
  rw [P.nx_y, nx_x]

theorem tri_x : (S.capReg X x o y α β γ).tri x = {x, o, y} := by
  change {x, (S.capReg X x o y α β γ).nx x, (S.capReg X x o y α β γ).pv x} = _
  rw [nx_x, P.pv_x]
theorem tri_E (hz : z = x ∨ z = o ∨ z = y) : (S.capReg X x o y α β γ).tri z = {x, o, y} := by
  rw [← P.tri_x (α := α) (β := β) (γ := γ)]
  refine P.glued.tri_eq P.link_x.1 ?_
  rw [P.tri_x]
  simpa using hz
theorem tri_R (hz : z ∈ S.A \ X) : (S.capReg X x o y α β γ).tri z = S.tri z :=
  P.same.tri P.tR.2 hz

omit P in
theorem R_eq : (S.capReg X x o y α β γ).A \ {x, o, y} = (S.A \ X) \ {x, o, y} := by
  change ((S.A \ X) ∪ {x, o, y}) \ {x, o, y} = _
  exact Finset.union_sdiff_right _ _

theorem compl_E : (S.capReg X x o y α β γ).A \ {x, o, y} = S.A \ X := by
  rw [R_eq]
  refine Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.2 fun z hz h1 => ?_)
  obtain ⟨h2, h3, h4⟩ := P.ne_R (Finset.mem_sdiff.1 hz).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1
  tauto

theorem compl_R : (S.capReg X x o y α β γ).A \ (S.A \ X) = {x, o, y} := by
  ext z
  rw [Finset.mem_sdiff, mem_A]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h1 => h1.1.resolve_left h1.2, fun h1 => ⟨Or.inr h1, fun h2 => ?_⟩⟩
  obtain ⟨h3, h4, h5⟩ := P.ne_R (Finset.mem_sdiff.1 h2).2
  tauto

theorem tset_E : (S.capReg X x o y α β γ).TSet {x, o, y} := by
  rw [← P.tri_x (α := α) (β := β) (γ := γ)]
  exact P.glued.tset_tri P.link_x.1

theorem tset_R : (S.capReg X x o y α β γ).TSet (S.A \ X) := by
  rw [← P.compl_E (α := α) (β := β) (γ := γ)]
  exact P.tset_E.compl P.glued

theorem exits_E : (S.capReg X x o y α β γ).exits {x, o, y} = {x, y} := by
  ext z
  rw [mem_exits]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hR : ∀ w, S.lk w ∈ S.A \ X → ¬ (S.lk w = x ∨ S.lk w = o ∨ S.lk w = y) := by
    intro w h1 h2
    obtain ⟨h3, h4, h5⟩ := P.ne_R (Finset.mem_sdiff.1 h1).2
    tauto
  constructor
  · rintro ⟨h1, h2, -⟩
    rcases h1 with h1 | rfl | h1
    · exact Or.inl h1
    · exact absurd h2 P.not_link_o
    · exact Or.inr h1
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, P.link_x, hR _ P.x_mem.2.2⟩
    · exact ⟨Or.inr (Or.inr rfl), P.link_y, hR _ P.y_mem.2.2⟩

theorem twin_R : Twin (S.res (S.A \ X)) ((S.capReg X x o y α β γ).res (S.A \ X)) :=
  Twin.of_same P.same P.tR

theorem o_card : ({x, o, y} : Finset D).card = 3 :=
  Finset.card_eq_three.2 ⟨x, o, y, P.ox.symm, P.ne, P.oy, rfl⟩

theorem sum_E {M : Type*} [AddCommMonoid M] (f : D → M) :
    ∑ z ∈ ({x, o, y} : Finset D), f z = f x + (f o + f y) := by
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simpa using P.oy
  · simpa using ⟨P.ox.symm, P.ne⟩

theorem card : (S.capReg X x o y α β γ).A.card + X.card = S.A.card + 3 := by
  have h1 : (S.capReg X x o y α β γ).A.card = (S.A \ X).card + ({x, o, y} : Finset D).card := by
    refine Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun z hz h1 => ?_)
    obtain ⟨h2, h3, h4⟩ := P.ne_R (Finset.mem_sdiff.1 hz).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    tauto
  rw [h1, P.o_card]
  have := Finset.card_sdiff_add_card_eq_card P.ts.1
  omega

theorem W_E : (S.capReg X x o y α β γ).W ∩ {x, o, y} = {o} := by
  ext z
  rw [Finset.mem_inter, mem_W, Finset.mem_singleton]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, rfl | h2 | rfl⟩
    · exact absurd P.link_x h1.2
    · exact h2
    · exact absurd P.link_y h1.2
  · rintro rfl
    exact ⟨P.wall_o, Or.inr (Or.inl rfl)⟩

theorem val6_E : ((S.capReg X x o y α β γ).res {x, o, y}).val6 = 18 := by
  rw [val6_res P.tset_E.1, P.o_card, P.W_E, P.exits_E, P.sum_E, P.sum_E, P.dm_x, dm_o, P.dm_y,
    am_E (Or.inl rfl), am_E (Or.inr (Or.inl rfl)), am_E (Or.inr (Or.inr rfl)),
    Finset.card_singleton, Finset.card_pair P.ne]
  rfl

end CapG

theorem Twin.val6 {P Q : Reg D V} (H : Twin P Q) : Q.val6 = P.val6 := by
  have hW : Q.W = P.W := by
    ext z
    rw [mem_W, mem_W]
    refine ⟨fun h1 => ⟨H.A ▸ h1.1, fun h2 => h1.2 (H.link_imp h2)⟩,
      fun h1 => ⟨by rw [H.A]; exact h1.1, fun h2 => h1.2 (H.symm.link_imp h2)⟩⟩
  unfold Reg.val6
  rw [hW, H.A, Finset.sum_congr rfl H.same.dm, Finset.sum_congr rfl H.same.am]

/-- **The weight of the new complex**: `w(S₀) + w(X) = w(S) + 4`. Here `val6` is `6 (w - 1)` -/
theorem CapG.val6 (P : S.CapG X x o y) :
    (S.capReg X x o y α β γ).val6 + (S.res X).val6 = S.val6 + 18 := by
  have h1 := P.glued (α := α) (β := β) (γ := γ) |>.val6_split P.tset_E
  have h2 := P.h.val6_split P.ts
  rw [P.compl_E, P.twin_R.val6, P.val6_E, P.exits_E, Finset.card_pair P.ne] at h1
  rw [P.ex, Finset.card_pair P.ne] at h2
  omega

section Cap
variable (Q : CapOf r S d k X x y κ c₁ c₂ o α β γ)
include Q

theorem CapOf.capG : S.CapG X x o y :=
  ⟨Q.M.glued, Q.H.ts, Q.H.ex, Q.H.ne, Q.H.at_p, Q.oX, Q.ox, Q.oy⟩

/-- the hypotheses `CapG` hold after flips outside `X`, too -/
theorem CapOf.capG' (hT : Reach r d S T) (hs : Same X S T) : T.CapG X x o y := by
  have M := Q.M
  have hts := Q.H.ts
  refine ⟨(hT.ok M.ok).glued, hs.tset hts hT.A, ?_, Q.H.ne, ?_, Q.oX, Q.ox, Q.oy⟩
  · rw [exits_reach hT]
    exact Q.H.ex
  · rw [hs.dst hts.2 Q.H.y_mem.1, hs.org x Q.H.x_mem.1]
    exact Q.H.at_p

/-- the weight of the new complex -/
theorem CapOf.val6 : (S.capReg X x o y α β γ).val6 + (S.res X).val6 = S.val6 + 18 := Q.capG.val6

/-- the new complex has fewer triangles: `X` has at least two triangles, and `E` is one -/
theorem CapOf.card : (S.capReg X x o y α β γ).A.card < S.A.card := by
  have h1 := Q.capG.card (α := α) (β := β) (γ := γ)
  have h2 := Q.H.ts.three_dvd Q.M.glued
  have h3 := Q.big
  have h4 : 0 < X.card := Finset.card_pos.2 ⟨o, Q.oX⟩
  omega

end Cap

end Reg
end VertexGuards

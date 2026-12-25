/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sMatrix
public import LeanPool.AbstractElementaryCategoricity.Section7.MixedDescent
public import LeanPool.AbstractElementaryCategoricity.Section7.IsolatedStage
public import LeanPool.AbstractElementaryCategoricity.Section7.Bookkeeping

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: one fixed list on a stationary set (stationarity of cf > λ stages, continuity of S_i,
  Fodor, ρ^λ = ρ)
- excerpt: aec.tex 2977-2981 "Suppose not, and choose a failing list d_i at every stage with cf(i)
  > λ. The set of these stages is stationary in the regular cardinal ρ^+. ... Because S_i is
  continuous and |d_i| ≤ λ < cf(i), there is j(i) < i with d_i ⊆ S_{j(i)}. Fodor's pressing-down
  argument [Fod56] makes j(i) constant on a stationary subset. ... There are at most ρ^λ = ρ
  possible lists in the resulting fixed S_j. Partitioning the stationary subset into these ρ
  possibilities retains a stationary piece"
- note: piece of `infra_78s_stage`; reuses the order-theoretic `infra_78_stationary_high_cof`,
  `infra_78_stationary_fixed_list` (MixedDescent.lean). Interpretation: a list is counted up to
  reindexing by its length, a cardinal ≤ λ (the paper's "at most ρ^λ possible lists"). Stub (Dec
  8).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The stage cofinality is the cofinality of the initial segment below the stage. -/
theorem infra_78s_stageCof_eq {ρ : Cardinal.{u}} (i : (Order.succ ρ).ord.ToType) :
    General.stageCof78 i = Order.cof (Set.Iio i) := by
  change (Ordinal.ToType.toOrd i).val.cof = _
  let f : Set.Iio i → Set.Iio (Ordinal.ToType.toOrd i).val := fun j =>
    ⟨(Ordinal.ToType.toOrd j.val).val, Ordinal.ToType.mk.symm.lt_iff_lt.2 j.property⟩
  have hf : StrictMono f := fun a b hab => by
    change (Ordinal.ToType.toOrd a.val).val < (Ordinal.ToType.toOrd b.val).val
    exact Ordinal.ToType.mk.symm.lt_iff_lt.2 hab
  have hfs : Function.Surjective f := by
    intro α
    refine ⟨⟨infra78Stg i α.val α.property, infra_78_stg_lt i α.val α.property⟩, ?_⟩
    apply Subtype.ext
    change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk _)).val = α.val
    rw [OrderIso.symm_apply_apply]
  have e := (hf.orderIsoOfSurjective f hfs).trans Ordinal.ToType.mk
  rw [OrderIso.cof_congr e, Ordinal.cof_toType]

/-- **One fixed list on a stationary set.** If at every stage of cofinality `> λ` some list of
length `≤ λ` from `S_i` has property `P`, then for one stage `j` and one list `w` in `Y_j` (indexed
by a subset of `λ`), stationarily many stages `i ≥ j` have `P` for `w` moved to `Y_i`, up to
reindexing. -/
theorem infra_78s_st_fodor {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ κ ρ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible}
    {X : W.Object μ hμ} {p : TupleOver K S W hμ X} {seq : ApproximationSequence p}
    (M : General.Matrix78 W hμ hκ X p seq ρ) (hμ0 : ℵ₀ ≤ μ) (hμρ : μ < ρ) (hpow : ρ ^ μ = ρ)
    (P : ∀ i (J : Type u), (J → Occurrence K S (W.asSystem hκ (M.Ys i))) → Prop)
    (hP : ∀ i, μ < General.stageCof78 i →
      ∃ (J : Type u) (d : J → Occurrence K S (W.asSystem hκ (M.Ys i))), #J ≤ μ ∧
        (∀ a, d a ∈ M.Sb i) ∧ P i J d) :
    ∃ (j : (Order.succ ρ).ord.ToType) (T : Set μ.ord.ToType)
      (w : T → Occurrence K S (W.asSystem hκ (M.Ys j))),
      IsStationary {i | ∃ hji : j ≤ i, μ < General.stageCof78 i ∧
        ∃ (J : Type u) (e : J ≃ T), P i J ((M.stY j i hji).mapOcc ∘ w ∘ e)} := by
  classical
  have hρ : ℵ₀ ≤ ρ := hμ0.trans hμρ.le
  -- "Because S_i is continuous and |d_i| ≤ λ < cf(i), there is j(i) < i with d_i ⊆ S_{j(i)}."
  have hearly : ∀ i, μ < General.stageCof78 i →
      ∃ (m : (Order.succ ρ).ord.ToType) (_ : m < i) (T : Set μ.ord.ToType) (w : T → M.Sb m)
        (J : Type u) (e : J ≃ T), P i J ((M.stY m i (le_of_lt ‹m < i›)).mapOcc ∘
          (Subtype.val ∘ w) ∘ e) := by
    intro i hi
    obtain ⟨J, d, hJ, hd, hPd⟩ := hP i hi
    rw [infra_78s_stageCof_eq] at hi
    have hlim : Order.IsSuccLimit i := infra_78_highcof_limit hμ0 hi
    have H : ∀ a, ∃ k : Set.Iio i, ∃ y ∈ M.Sb k.val,
        (M.stY k.val i (le_of_lt k.property)).mapOcc y = d a := by
      intro a
      obtain ⟨k, hk, y, hy, hyd⟩ := M.S_cont i hlim (d a) (hd a)
      exact ⟨⟨k, hk⟩, y, hy, hyd⟩
    choose g y hy hyd using H
    have hnc : ¬ IsCofinal (Set.range g) := fun hc =>
      (Order.cof_le hc).not_gt ((Cardinal.mk_range_le.trans hJ).trans_lt hi)
    rw [IsCofinal] at hnc
    push Not at hnc
    obtain ⟨m, hm⟩ := hnc
    have hgm : ∀ a, (g a).val ≤ m.val := fun a => le_of_lt (hm _ ⟨a, rfl⟩)
    obtain ⟨emb⟩ : Nonempty (J ↪ μ.ord.ToType) := by
      rw [← Cardinal.le_def, Cardinal.mk_ord_toType]; exact hJ
    let e : J ≃ Set.range emb := Equiv.ofInjective emb emb.injective
    let w : Set.range emb → M.Sb m.val := fun t =>
      ⟨(M.stY (g (e.symm t)).val m.val (hgm _)).mapOcc (y (e.symm t)),
        M.S_mono _ _ (hgm _) ⟨_, hy _, rfl⟩⟩
    refine ⟨m.val, m.property, Set.range emb, w, J, e, ?_⟩
    have heq : (M.stY m.val i (le_of_lt m.property)).mapOcc ∘ (Subtype.val ∘ w) ∘ e = d := by
      funext a
      simp only [Function.comp_apply, w]
      rw [← SystemArrow.mapOcc_comp, M.stY_comp, hyd, Equiv.symm_apply_apply]
    rw [heq]; exact hPd
  choose mf hmf Tf wf Jf ef hPf using hearly
  -- the normalized lists: a stage, an index set `T ⊆ λ`, entries in `S_m`
  let L : Type u := Σ m : (Order.succ ρ).ord.ToType, Σ T : Set μ.ord.ToType, (T → M.Sb m)
  let dd : (Order.succ ρ).ord.ToType → L := fun i =>
    if h : μ < General.stageCof78 i then ⟨mf i h, Tf i h, wf i h⟩
    else ⟨i, ∅, fun t => t.property.elim⟩
  let inS : (Order.succ ρ).ord.ToType → L → Prop := fun j x => x.1 = j
  -- "There are at most ρ^λ = ρ possible lists in the resulting fixed S_j."
  have hcount : ∀ j, #{x : L // inS j x} ≤ ρ := by
    intro j
    have h1 : #{x : L // inS j x} ≤ #(Σ T : Set μ.ord.ToType, (T → M.Sb j)) := by
      let F : {x : L // inS j x} → (Σ T : Set μ.ord.ToType, (T → M.Sb j)) := fun x =>
        match x with
        | ⟨⟨_, T, w⟩, rfl⟩ => ⟨T, w⟩
      refine Cardinal.mk_le_of_injective (f := F) ?_
      rintro ⟨⟨m, T, w⟩, hx⟩ ⟨⟨m', T', w'⟩, hx'⟩ hEq
      simp only [inS] at hx hx'
      subst hx hx'
      simp only [F, Sigma.mk.inj_iff] at hEq
      obtain ⟨rfl, h2⟩ := hEq
      cases eq_of_heq h2
      rfl
    refine h1.trans ?_
    rw [Cardinal.mk_sigma]
    have hterm : ∀ T : Set μ.ord.ToType, #(T → M.Sb j) ≤ ρ := by
      intro T
      rw [← Cardinal.power_def]
      calc #(M.Sb j) ^ #T ≤ ρ ^ #T := Cardinal.power_le_power_right (M.S_card j)
        _ ≤ ρ ^ μ := Cardinal.power_le_power_left (aleph0_pos.trans_le hρ).ne'
            ((Cardinal.mk_set_le T).trans (Cardinal.mk_ord_toType μ).le)
        _ = ρ := hpow
    calc Cardinal.sum (fun T : Set μ.ord.ToType => #(T → M.Sb j))
        ≤ Cardinal.sum (fun _ : Set μ.ord.ToType => ρ) := Cardinal.sum_le_sum _ _ hterm
      _ = #(Set μ.ord.ToType) * ρ := by simp only [Cardinal.sum_const, Cardinal.lift_id]
      _ ≤ ρ * ρ := by
          refine mul_le_mul' ?_ le_rfl
          rw [Cardinal.mk_set, Cardinal.mk_ord_toType, ← hpow]
          exact Cardinal.power_le_power_right
            ((Cardinal.natCast_lt_aleph0 (n := 2)).le.trans hρ)
      _ = ρ := Cardinal.mul_eq_self hρ
  have hT : IsStationary {i : (Order.succ ρ).ord.ToType | μ < General.stageCof78 i} := by
    simp only [infra_78s_stageCof_eq]
    exact infra_78_stationary_high_cof ρ μ hμ0 hμρ
  have hd : ∀ i ∈ {i : (Order.succ ρ).ord.ToType | μ < General.stageCof78 i},
      ∃ j < i, inS j (dd i) := by
    intro i hi
    have hi' : μ < General.stageCof78 i := hi
    refine ⟨mf i hi', hmf i hi', ?_⟩
    simp [inS, dd, hi']
  -- Fodor, then the partition into `ρ` pieces
  obtain ⟨j, d₀, hd₀, hstat⟩ := infra_78_stationary_fixed_list ρ hρ inS hcount hT dd hd
  obtain ⟨m₀, T₀, w₀⟩ := d₀
  simp only [inS] at hd₀
  subst hd₀
  refine ⟨m₀, T₀, Subtype.val ∘ w₀, hstat.mono ?_⟩
  rintro i ⟨hi, hdi⟩
  simp only [Set.mem_ofPred_eq] at hi hdi ⊢
  have key : ∀ (m : (Order.succ ρ).ord.ToType) (hm : m < i) (T : Set μ.ord.ToType)
      (w : T → M.Sb m) (J : Type u) (e : J ≃ T),
      (⟨m, T, w⟩ : L) = ⟨m₀, T₀, w₀⟩ →
      P i J ((M.stY m i (le_of_lt hm)).mapOcc ∘ (Subtype.val ∘ w) ∘ e) →
      ∃ hji : m₀ ≤ i, μ < General.stageCof78 i ∧ ∃ (J : Type u) (e : J ≃ T₀),
        P i J ((M.stY m₀ i hji).mapOcc ∘ (Subtype.val ∘ w₀) ∘ e) := by
    intro m hm T w J e hE hPw
    simp only [Sigma.mk.inj_iff] at hE
    obtain ⟨rfl, hE2⟩ := hE
    simp only [heq_eq_eq, Sigma.mk.inj_iff] at hE2
    obtain ⟨rfl, hE3⟩ := hE2
    have := eq_of_heq hE3
    subst this
    exact ⟨le_of_lt hm, hi, J, e, hPw⟩
  have hdd : dd i = ⟨mf i hi, Tf i hi, wf i hi⟩ := by simp [dd, hi]
  have hdi' : (⟨mf i hi, Tf i hi, wf i hi⟩ : L) = ⟨m₀, T₀, w₀⟩ := hdd.symm.trans hdi
  exact key _ (hmf i hi) _ _ _ _ hdi' (hPf i hi)

end
end AEC

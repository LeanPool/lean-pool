/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Skeleton.Geometry
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Connected-contour entropy for the actual torus Gibbs words. An
unrestricted weighted subsets product is used only as a positive
majorant, never as a physical independence assertion. -/

@[expose] public section

namespace C183Skeleton
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Cold C183Walls C183X C183Dipole in
/-- The finite family of bond sets of the domain-wall components of `s`. -/
def wallFamily (s : Mark L) : Finset (Finset (Bond L)) := univ.image (wallBonds s)

open Classical Finset C183Cold C183Walls C183X C183Dipole in
theorem wall_family_inj (s : Mark L) : Function.Injective (wallBonds s) := by
  intro c d he
  obtain ⟨e,h⟩ := wall_nonempty s c
  have h' : e∈wallBonds s d := he ▸ h
  obtain ⟨_,a⟩ := (mem_wall s c e).mp h
  obtain ⟨_,b⟩ := (mem_wall s d e).mp h'
  exact a.symm.trans b

open Classical Finset C183Cold C183Walls C183X C183Dipole in
theorem family_union (s : Mark L) : (wallFamily s).biUnion id=cutBonds s := by
  ext e
  simp only [wallFamily,mem_biUnion,mem_image,mem_univ,true_and,id_eq,mem_cut]
  constructor
  · rintro ⟨E,⟨c,hc⟩,he⟩
    exact ((mem_wall _ _ _).mp (hc.symm ▸ he)).1
  · intro h
    exact ⟨wallBonds s (wallOf s ⟨e,h⟩),⟨_,rfl⟩,(mem_wall _ _ _).mpr ⟨h,rfl⟩⟩

open Classical Finset C183Cold C183Walls C183X C183Dipole in
theorem family_card_add (s : Mark L) : (∑ E∈wallFamily s,E.card)=(cutBonds s).card := by
  unfold wallFamily
  rw [sum_image (fun _ _ _ _ h=>wall_family_inj s h)]
  exact wall_card_sum s

open Classical Finset C183Cold C183Walls C183X C183Dipole in
/-- Encode a configuration by its spin at the origin and its family of domain-wall bond sets. -/
def wallCode (s : Mark L) : Bool × Finset (Finset (Bond L)) := (s 0 0,wallFamily s)

open Classical Finset C183Cold C183Walls C183X C183Dipole in
theorem wall_code_inj : Function.Injective (wallCode : Mark L→Bool × Finset (Finset (Bond L))) := by
  intro u v eq
  apply code_injective
  have fst : u 0 0=v 0 0 := congrArg Prod.fst eq
  refine Prod.ext fst ?_
  change cutBonds u=cutBonds v
  rw [←family_union,←family_union,show wallFamily u=wallFamily v from congrArg Prod.snd eq]

open Classical Finset C183Cold C183Walls C183X C183Dipole in
theorem family_possible (L4 : 4 ≤ L) (s : Mark L) : wallFamily s ⊆ possibleWalls L := by
  intro e h
  obtain ⟨c,_,rfl⟩ := mem_image.mp h
  exact actual_wall_in_universe L4 s c

open Classical Finset C183Cold C183Walls C183X C183Dipole in
/-- The configuration has a domain-wall component with at least `R` bonds. -/
def hasLong (R : ℕ) (s : Mark L) : Prop := ¬shortOnly R s

open Classical Finset C183Cold C183Walls C183X C183Dipole in
/-- The sum of cold weights of configurations with at least one long domain wall. -/
def longMass (β J t : ℝ) (a : Mark L) (R : ℕ) : ℝ :=
  ∑ s : Mark L, if hasLong R s then coldWeight β J t a s else 0

open Classical Finset C183Cold C183Walls C183X C183Dipole in
theorem long_requires_perimeter {R : ℕ} {s : Mark L} (h : hasLong R s) :
    R≤(cutBonds s).card := by
  have e : ∃ w : Wall s, R≤(wallBonds s w).card := by
    by_contra! z
    exact h z
  obtain ⟨w,hw⟩ := e
  exact hw.trans (card_le_card (fun t ht => (mem_cut s t).mpr ((mem_wall _ _ _).mp ht).1))

open Classical Finset C183Cold C183Walls C183X C183Dipole in
theorem family_prod_bound (L4 : 4 ≤ L) (k : ℝ) :
    (∑ s : Mark L,∏ E∈wallFamily s, Real.exp (-k*(E.card:ℝ))) ≤
      2*Real.exp (∑ E∈possibleWalls L, Real.exp (-k*(E.card:ℝ))) := by
  let f (E : Finset (Bond L)) := Real.exp (-k*(E.card:ℝ))
  let g (s : Bool × Finset (Finset (Bond L))) := ∏ E∈s.2,f E
  have sub : univ.image (wallCode : Mark L → _) ⊆ (univ:Finset Bool) ×ˢ
    (possibleWalls L).powerset := by
    intro z hz
    obtain ⟨s,_,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_univ _,mem_powerset.mpr (family_possible L4 s)⟩
  have expand : ∏ E∈possibleWalls L,(1+f E) =
      ∑ B∈(possibleWalls L).powerset,∏ E∈B,f E := by
    simpa only [add_comm,prod_const_one,mul_one] using
      Finset.prod_add f (fun _=> (1:ℝ)) (possibleWalls L)
  calc
    _ = ∑ s ∈ univ.image (wallCode : Mark L → _),g s := by
      rw [sum_image (fun _ _ _ _ h=>wall_code_inj h)]
      rfl
    _ ≤ ∑ s ∈ (univ:Finset Bool) ×ˢ (possibleWalls L).powerset,g s :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>prod_nonneg (fun _ _=>(Real.exp_pos _).le))
    _ = 2*∏ E∈possibleWalls L,(1+f E) := by
      rw [sum_product]
      change (∑ _ : Bool, ∑ B∈(possibleWalls L).powerset,∏ E∈B,f E)=_
      rw [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,←expand]
    _ ≤ _ := by
      rw [Real.exp_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.prod_le_prod₀ (fun E _ => by dsimp [f]; positivity)
        (fun E _=> by rw [add_comm]; exact Real.add_one_le_exp (f E))

open Classical Finset C183Cold C183Walls C183X C183Dipole in
theorem geometric_from_four {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (N : ℕ) :
    (∑ p ∈ Icc 4 N, q^p) ≤ q^4/(1-q) := by
  have gg : Summable (fun n : ℕ => q^n) := summable_geometric_of_lt_one q0 q1
  have inject (a : ℕ) (ha : a∈Icc 4 N) (b : ℕ) (hb : b∈Icc 4 N)
      (h : a-4=b-4) : a=b := by
    have aa := (mem_Icc.mp ha).1
    have bb := (mem_Icc.mp hb).1
    omega
  have geom : (∑ p ∈ Icc 4 N, q^(p-4)) ≤ (1-q)⁻¹ := by
    rw [←sum_image inject,←tsum_geometric_of_lt_one q0 q1]
    exact gg.sum_le_tsum _ (fun _ _=>pow_nonneg q0 _)
  calc
    _ = q^4 * (∑ p ∈ Icc 4 N, q^(p-4)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      rw [←pow_add,show 4+(p-4)=p by have := (mem_Icc.mp hp).1; omega]
    _ ≤ _ := (mul_le_mul_of_nonneg_left geom (pow_nonneg q0 _)).trans_eq (by rw [div_eq_mul_inv])

open Classical Finset C183Cold C183Walls C183X C183Dipole in
theorem contour_pressure_bound {k : ℝ} (q1 : (64 : ℝ) * Real.exp (-k) < 1) :
    (∑ E∈possibleWalls L,Real.exp (-k*(E.card:ℝ))) ≤
      (2*(L:ℝ)^2) * ((64*Real.exp (-k))^4/(1-64*Real.exp (-k))) := by
  let q := 64*Real.exp (-k)
  have q0 : 0≤q := by dsimp [q]; positivity
  let f (E : Finset (Bond L)) := Real.exp (-k*(E.card:ℝ))
  let N := 2*(L*L)
  let A := possibleWalls L
  let P := Icc 4 N
  have cb : Fintype.card (Bond L)=N := by
    simp [N,Bond,Fintype.card_prod,Fintype.card_bool,ZMod.card]
  have fit : ∀ e∈A, e.card∈P := by
    intro e he
    refine mem_Icc.mpr ⟨((mem_filter.mp he).2).1,?_⟩
    rw [←cb]
    exact card_le_univ _
  have fib :
      (∑ p∈P, ∑ E∈A with E.card=p,f E) = ∑ E∈A,f E :=
    sum_fiberwise_of_maps_to (g:=fun E : Finset (Bond L)=>E.card) fit f
  have fiber_bound (p : ℕ) : (∑ E∈A with E.card=p,f E) ≤ (N:ℝ)*q^p := by
    have eq : (∑ E∈A with E.card=p,f E)=
        (((A.filter (fun E => E.card=p)).card):ℝ)*Real.exp (-k*(p:ℝ)) := by
      rw [←nsmul_eq_mul,←sum_const]; apply sum_congr rfl
      intro e he
      dsimp [f]; rw [(mem_filter.mp he).2]
    rw [eq]
    have count : ((((A.filter (fun E => E.card=p)).card):ℕ):ℝ)≤(N:ℝ)*64^p := by
      exact_mod_cast possible_by_size (L:=L) p
    calc
      _ ≤ ((N:ℝ)*64^p)*Real.exp (-k*(p:ℝ)) :=
        mul_le_mul_of_nonneg_right count (Real.exp_pos _).le
      _ = _ := by
        rw [show -k*(p:ℝ)=(p:ℝ)*(-k) by ring,Real.exp_natCast_mul]
        unfold q
        rw [mul_pow,mul_assoc]
  change (∑ E∈A,f E)≤_
  rw [←fib]
  apply (sum_le_sum (fun p _=>fiber_bound p)).trans
  rw [←mul_sum,show (N:ℝ)=2*(L:ℝ)^2 by norm_cast; ring]
  exact mul_le_mul_of_nonneg_left (geometric_from_four q0 q1 N) (by positivity)

open Classical Finset C183Cold C183Walls C183X C183Dipole in
/-- Native nonempty-wall suppression relative to the two actual empty
families. Separate rate parameters allow spending only the desired amount
of energy on the long component, not on every marked contour. -/
theorem nonempty_ratio {β J t k r : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t)
    (r0 : 0 ≤ r) (spend : k + r ≤ 2 * β * (J - t))
    (L4 : 4 ≤ L) (a : Mark L) {R : ℕ} (hRL : R ≤ L) (q1 : 64 * Real.exp (-k) < 1) :
    longMass β J t a R / (emptyMass β J t a hRL true+emptyMass β J t a hRL false) ≤
      Real.exp (-r*(R:ℝ) + (2*(L:ℝ)^2)*((64*Real.exp (-k))^4/(1-64*Real.exp (-k)))) := by
  have term (s : Mark L) :
      (if hasLong R s then coldWeight β J t a s else 0) ≤
        Real.exp (-r*(R:ℝ))*∏ E∈wallFamily s,Real.exp (-k*(E.card:ℝ)) := by
    by_cases h : hasLong R s
    · rw [ite_eq_left h,←Real.exp_sum,←mul_sum,←Real.exp_add]
      have count : (∑ E∈wallFamily s,(E.card:ℝ))=((cutBonds s).card:ℝ) := by
        exact_mod_cast family_card_add s
      rw [count]
      have b : (R:ℝ)≤((cutBonds s).card:ℝ) := by exact_mod_cast long_requires_perimeter h
      apply (native_weight_bound (J:=J) β0 t0 a s).trans
      apply Real.exp_le_exp.mpr
      have a1 :=
        mul_le_mul_of_nonpos_left (cut_energy_below_by_total (J:=J) t0 s) (neg_nonpos.mpr β0)
      rw [←actual_perimeter] at a1
      nlinarith only [a1,mul_le_mul_of_nonneg_left b r0,
        mul_le_mul_of_nonneg_right spend (show 0≤((cutBonds s).card:ℝ) by positivity)]
    · rw [ite_eq_right h]
      exact mul_nonneg (Real.exp_pos _).le (prod_nonneg (fun _ _=>(Real.exp_pos _).le))
  have mass : longMass β J t a R ≤ 2*Real.exp
      (-r*(R:ℝ)+(2*(L:ℝ)^2)*((64*Real.exp (-k))^4/(1-64*Real.exp (-k)))) := by
    unfold longMass
    apply (sum_le_sum (fun s _=>term s)).trans
    rw [←mul_sum]
    apply (mul_le_mul_of_nonneg_left (family_prod_bound L4 k) (Real.exp_pos _).le).trans
    rw [show Real.exp (-r*(R:ℝ))*(2*Real.exp (∑ E∈possibleWalls L,Real.exp (-k*(E.card:ℝ)))) =
      2*Real.exp (-r*(R:ℝ)+∑ E∈possibleWalls L,Real.exp (-k*(E.card:ℝ))) by rw [Real.exp_add]; ring]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (add_le_add_right (contour_pressure_bound (L:=L) q1) _)) (by norm_num)
  have den : 2≤emptyMass β J t a hRL true+emptyMass β J t a hRL false := by
    linarith [empty_has_ground (β:=β) (J:=J) t0 a hRL true,
      empty_has_ground (β:=β) (J:=J) t0 a hRL false]
  apply (div_le_iff₀ (by linarith : 0<emptyMass β J t a hRL true+emptyMass β J t a hRL false)).mpr
  exact mass.trans
    (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left den (Real.exp_pos _).le)

end
end C183Skeleton

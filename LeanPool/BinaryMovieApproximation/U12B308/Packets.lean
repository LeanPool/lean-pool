/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B303.Campbell
public import LeanPool.BinaryMovieApproximation.U12B220.SegmentCount

/-! The S2 ideal crossing law is the actual measure of the *whole
physical* CP54 packets, including both sides of the selected center. -/

@[expose] public section
namespace U12B308
open Set Filter MeasureTheory A62U12.Ideal A62U12.Path
open U12B176 U12B206 U12B209 U12B216 U12B220 U12B303
noncomputable section



open scoped Classical ENNReal NNReal Topology in
/-- Contiguous durations with the center visit in position l. This
uses the literal order of a complete physical jump packet. -/
def rootPacket (l r : ℕ) (v : Lengths) : Fin (l+r)→ℝ :=
  fun j => v ((j.val:ℤ)-(l:ℤ))

open scoped Classical ENNReal NNReal Topology in
theorem root_packet_meas (l r : ℕ) : Measurable (rootPacket l r) :=
  Measurable.of_eval fun j=>measurable_coe_nnreal_real.comp (measurable_pi_apply ((j.val:ℤ)-(l:ℤ)))

open scoped Classical ENNReal NNReal Topology in
private def packetAt {v : Lengths} (h : good v) (b : Bool) (a : ℝ) (n : ℤ)
    (l r : ℕ) : Packet (filmOf b (v,a)) l r (edge v n-a) where
  time j := edge v ((j.val:ℤ)-(l:ℤ)+n)-a
  center := by simp
  realJump j := (physical_edges h b a _).mpr ⟨_,rfl⟩
  consecutive j := sub_lt_sub_right (edge_strict h (by simp)) a
  noIntervening j s hs x e q := by
    obtain ⟨m,em⟩:=(physical_edges h b a s).mp ⟨x,e,q⟩
    have left : edge v ((j.castSucc.val:ℤ)-(l:ℤ)+n)<edge v m := by
      have hh := hs.1
      change edge v ((j.castSucc.val:ℤ)-(l:ℤ)+n)-a<s at hh
      linarith only [hh,em]
    have right : edge v m<edge v ((j.succ.val:ℤ)-(l:ℤ)+n) := by
      have hh := hs.2
      change s<edge v ((j.succ.val:ℤ)-(l:ℤ)+n)-a at hh
      linarith only [hh,em]
    have L := (edge_strict h).lt_iff_lt.mp left
    have R := (edge_strict h).lt_iff_lt.mp right
    simp only [Fin.val_castSucc,Fin.val_succ,Int.natCast_succ] at L R
    omega

open scoped Classical ENNReal NNReal Topology in
private theorem packet_durations {v : Lengths} (h : good v) (b : Bool) (a : ℝ)
    (n : ℤ) (l r : ℕ) :
    blockDurations (packetAt h b a n l r).time=rootPacket l r (reroot n v) := by
  funext j
  change (edge v ((j.succ.val:ℤ)-(l:ℤ)+n)-a) -
      (edge v ((j.castSucc.val:ℤ)-(l:ℤ)+n)-a)=v ((j.val:ℤ)-(l:ℤ)+n)
  simp only [Fin.val_castSucc,Fin.val_succ,Int.natCast_succ]
  rw [show (j.val:ℤ)+1-(l:ℤ)+n=(j.val:ℤ)-(l:ℤ)+n+1 by omega,edge_next]
  ring

open scoped Classical ENNReal NNReal Topology in
private def packetPay (l r : ℕ) (G : Set (Fin (l + r) → ℝ)) (q : ℝ × Lengths) : ℝ≥0∞ :=
  if rootPacket l r q.2∈G then 1 else 0

open scoped Classical ENNReal NNReal Topology in
private theorem exact_whole_packet_count {p : OriginSpace} (hp : good p.1) (b : Bool)
    (l r : ℕ) (G : Set (Fin (l + r) → ℝ)) :
    ENNReal.ofReal (fullNativeMarks l r G (filmOf b p))=
      ∑' n : ℤ,nativePay (packetPay l r G) b n p := by
  rcases p with ⟨v,a⟩
  let f := filmOf b (v,a)
  let g (n : ℤ) := edge v n-a
  let Q : ℝ→Prop := fun t=>∃ n : ℤ,t=g n ∧ rootPacket l r (reroot n v)∈G
  have inj : Function.Injective g := (show StrictMono g from fun _ _ e=>sub_lt_sub_right
    (edge_strict hp e) _).injective
  have H : ∀ t∈upJumps f 0 1,∃ P : Packet f l r t,blockDurations P.time∈G ↔ Q t := by
    intro t ht
    obtain ⟨n,_,eq⟩:=(actual_up_jump hp b a t).mp ht.2
    change t=g n at eq
    subst t
    refine ⟨packetAt hp b a n l r,?_⟩
    rw [packet_durations]
    exact ⟨fun h=>⟨n,rfl,h⟩,fun ⟨m,e,h⟩=>(inj e).symm ▸ h⟩
  rw [whole_packet_card f l r G Q H]
  let S : Set ℤ := {n | (on b n=true ∧ g n∈Ioc (0:ℝ) 1) ∧ rootPacket l r (reroot n v)∈G}
  let T : Set ℝ := {t | t∈upJumps f 0 1 ∧ Q t}
  have E : g '' S=T := by
    ext t
    constructor
    · rintro ⟨n,hn,rfl⟩
      exact ⟨⟨hn.1.2,(actual_up_jump hp b a _).mpr ⟨n,hn.1.1,rfl⟩⟩,n,rfl,hn.2⟩
    · rintro ⟨⟨ht,j⟩,m,em,Gm⟩
      obtain ⟨n,onB,en⟩:=(actual_up_jump hp b a t).mp j
      change t=g n at en
      have eq : n=m := inj (en.symm.trans em)
      subst m
      exact ⟨n,⟨⟨onB,en ▸ ht⟩,Gm⟩,en.symm⟩
  have tf : T.Finite := (upJumps_finite f 0 1).subset fun _ h=>h.1
  have sf : S.Finite := (E.symm ▸ tf).of_finite_image inj.injOn
  have cards : T.ncard=S.ncard := E ▸ ncard_image_of_injective S inj
  change ENNReal.ofReal (T.ncard:ℝ)=_
  rw [cards,Set.ncard_eq_toFinset_card _ sf,ENNReal.ofReal_natCast,tsum_eq_sum (s:=sf.toFinset)]
  · have eq (n : ℤ) (hn : n∈sf.toFinset) : nativePay (packetPay l r G) b n (v,a)=1 := by
      have h := sf.mem_toFinset.mp hn
      exact (ite_eq_left h.1).trans (ite_eq_left h.2)
    rw [Finset.sum_congr rfl eq]
    simp
  · intro n hn
    unfold nativePay packetPay
    by_cases h : on b n=true ∧ g n∈Ioc (0:ℝ) 1
    · have m : rootPacket l r (reroot n v)∉G := fun q=>hn (sf.mem_toFinset.mpr ⟨h,q⟩)
      rw [ite_eq_left h,ite_eq_right m]
    · exact ite_eq_right h

open scoped Classical ENNReal NNReal Topology in
/-- The exact physical CP54 whole-packet measure, for an arbitrary
measurable packet gate at any depth. There is no finite-window
truncation or latent replacement in either side. -/
theorem ideal_whole_packet_measure (k c hc) (l r : ℕ) {G : Set (Fin (l + r) → ℝ)}
    (mG : MeasurableSet G) :
    ENNReal.ofReal (wholeMean (idealPath k c hc) l r G)=
      (2:ℝ≥0∞)⁻¹ * atCross k c hc true (rootPacket l r ⁻¹' G) := by
  have Wm : Measurable (fullNativeMarks l r G) := fullNativeMarks_measurable l r mG
  have iW : Integrable (fullNativeMarks l r G) (idealPath k c hc) :=
    (ideal_oriented_rate k c hc).1.mono' Wm.aestronglyMeasurable (Eventually.of_forall fun f=>by
      have h := fullNativeMarks_bounds l r G f
      simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2)
  unfold wholeMean
  rw [ofReal_integral_eq_lintegral_ofReal iW
    (Eventually.of_forall fun f=>(fullNativeMarks_bounds l r G f).1)]
  unfold idealPath
  rw [lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,
    lintegral_map Wm.ennreal_ofReal (filmOf_meas false),lintegral_map Wm.ennreal_ofReal (filmOf_meas
      true)]
  simp only [smul_eq_mul,←mul_add]
  have eq (b : Bool) :
      (∫⁻ p,ENNReal.ofReal (fullNativeMarks l r G (filmOf b p)) ∂ordinary k c hc b)=
      ∫⁻ p,∑' n : ℤ,nativePay (packetPay l r G) b n p ∂ordinary k c hc b :=
    lintegral_congr_ae ((physical_good k c hc b).mono fun _ h=>exact_whole_packet_count h b l r G)
  let E := rootPacket l r ⁻¹' G
  have mE : MeasurableSet E := (root_packet_meas l r) mG
  have mF : Measurable (packetPay l r G) :=
    Measurable.ite (mE.preimage measurable_snd) measurable_const measurable_const
  rw [eq false,eq true,ideal_marked_campbell k c hc mF]
  have atT (v : Lengths) : (∫⁻ t in Ioc (0:ℝ) 1,packetPay l r G (t,v) ∂volume)=
      E.indicator (fun _=>1) v := by
    change (∫⁻ _t in Ioc (0:ℝ) 1,if rootPacket l r v∈G then (1:ℝ≥0∞) else 0 ∂volume)=_
    rw [setLIntegral_const,Real.volume_Ioc]
    norm_num [E,Set.indicator]
  simp_rw [atT]
  rw [lintegral_indicator mE,setLIntegral_const,one_mul]

open scoped Classical ENNReal NNReal Topology in
theorem ideal_whole_packet_mean (k c hc) (l r : ℕ) {G : Set (Fin (l + r) → ℝ)}
    (mG : MeasurableSet G) :
    wholeMean (idealPath k c hc) l r G=(atCross k c hc true).real (rootPacket l r ⁻¹' G)/2 := by
  have h := congrArg ENNReal.toReal (ideal_whole_packet_measure k c hc l r mG)
  have pos : 0≤wholeMean (idealPath k c hc) l r G :=
    integral_nonneg fun f=>(fullNativeMarks_bounds l r G f).1
  simpa only [ENNReal.toReal_ofReal pos,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofNat,
    Measure.real,div_eq_mul_inv,mul_comm] using h

end
end U12B308

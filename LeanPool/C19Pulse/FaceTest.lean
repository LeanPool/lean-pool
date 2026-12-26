/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanDarkEnergyDerivation. -/
module

public import LeanPool.C19Pulse.FacePickup

/-! # Face currents and receiver signals on the same free history -/

@[expose] public section

namespace C19Pulse.Station.FacePickup
open C19Pulse.V37Substrate C19Pulse.QuarterCell
open C19Pulse.BlochCarrierReduction C19Pulse.PsiPhaseCurrent
open C19Pulse.PopulationBound C19Pulse.SpatialRelease
open C19Pulse.TransportSplit C19Pulse.FaceFamily
open CircularSector CircularSector.Pulse
noncomputable section
open C19Pulse.EnergyTransfer C19Pulse.Line.Enclose.Rules

/-- Adjacent committed layers give a free history, with an exact predecessor
for the centered power measurement. -/
abbrev Layer := State Site

/-- Centered history starting with the reconstructed predecessor of a given layer pair. -/
def freePath (q n : Layer) : ℕ → Layer × Layer :=
  fun k => (fun x : Layer × Layer => (x.2, push grid dt x.1 x.2))^[k]
    (push grid dt n q, q)

theorem live (q n : Layer) : Clump.Free grid dt (freePath q n) := by
  intro k
  exact Function.iterate_succ_apply' _ k _

theorem nextLayer (q n : Layer) : freePath q n 1 = (q, n) := by
  rw [live q n 0]
  change (q, push grid dt (push grid dt n q) q) = (q,n)
  have undo : push grid dt (push grid dt n q) q = n := by
    rcases n with ⟨p,c⟩
    unfold push
    congr 1 <;> funext i j <;> simp only [stepVector] <;> ring
  rw [undo]

/-- Clock and signal record at the origin of that history. -/
def view (q n : Layer) := record grid 0 (freePath q n) 0
theorem asSample (q n : Layer) :
    view q n = sample grid 0 (push grid dt n q) q n := by
  unfold view record
  rw [nextLayer]
  rfl

/-- First layer of the two-amplitude test preparation. -/
def startLayer (p R : ℝ) := wave p p R

/-- Second layer with a free complex transverse multiplier. -/
def finishLayer (p R : ℝ) (u : ℂ) := wave (ac p) (bc p 1) (u * R)

/-- Normalized one-step response to the scalar load. -/
def gain (p R : ℝ) : ℝ := 1 - load p p R / 24

theorem halfWave (p R : ℝ) (u : ℂ) (i : Site) :
    let q := startLayer p R
    let n := finishLayer p R u
    half (read (push grid dt n q) i) (read n i) =
      vec 0 ((u - (gain p R : ℂ)) * R * X i) := by
  funext j
  dsimp only [half,read,optical,push,stepVector,startLayer,finishLayer]
  by_cases hj : j = 0
  · subst j
    simp [vec]
  simp only [ite_eq_right hj,transverseForce p p R i j hj,stepSq,gain]
  fin_cases j
  · exact (hj rfl).elim
  all_goals
    simp [wave,vec]
    ring

theorem facePower (w R g : ℝ) (u : ℂ) :
    chiBondCurrent w (vec 0 R) (vec 0 (R * Complex.I))
      (vec 0 ((u - g) * R)) (vec 0 ((u - g) * R * Complex.I)) = -4 * w * R ^ 2 * u.im := by
  simp [chiBondCurrent,realPair,c3Add,difference,vec,Fin.sum_univ_succ,
    Complex.mul_re,Complex.mul_im]
  ring

theorem x0 : X 0 = 1 := rfl
theorem yz0 : YZ 0 = 1 := by
  change (1:ℂ)*1 = 1
  ring

theorem flux (p R : ℝ) (u : ℂ) (d : C19Neighbor) (hd : c19Coord 0 d = 1) :
    let q := startLayer p R
    let n := finishLayer p R u
    localPower grid (push grid dt n q) q n 0 d = -4*c19Weight d*R^2*u.im := by
  have rd (i : Site) : read (startLayer p R) i = vec 0 (R*X i) := by
    funext j
    fin_cases j <;> simp [read,optical,startLayer,wave,vec]
  dsimp only [localPower]
  rw [halfWave p R u,halfWave p R u,rd,rd,xHop,hd,x0]
  simp only [TransportSplit.turn,one_ne_zero,↓reduceIte,mul_one]
  exact facePower _ _ _ _

theorem powerPos (p : ℝ) {R : ℝ} (hr : 0 < R) {u : ℂ} (hu : u.im < 0) :
    0 < (view (startLayer p R) (finishLayer p R u)).energy := by
  have dir (d : C19Neighbor) (hd : c19Coord 0 d = 1) :
      0 < localPower grid (push grid dt (finishLayer p R u) (startLayer p R))
        (startLayer p R) (finishLayer p R u) 0 d := by
    rw [flux p R u d hd]
    have cw : 0 < c19Weight d := by unfold c19Weight; split <;> norm_num
    rw [show -4*c19Weight d*R^2*u.im = 4*c19Weight d*R^2*(-u.im) by ring]
    have : 0 < -u.im := neg_pos.mpr hu
    positivity
  rw [asSample]
  simp only [sample]
  apply Finset.sum_pos'
  · intro d _
    split
    · exact (dir _ ‹_›).le
    exact le_rfl
  refine ⟨0,Finset.mem_univ _,?_⟩
  rw [ite_eq_left (show c19Coord 0 0 = 1 by decide)]
  exact dir 0 (by decide)

theorem beatClock {p : ℝ} (hp : p ∈ domain) (R : ℝ) (u : ℂ) :
    (view (startLayer p R) (finishLayer p R u)).clock = clk p := by
  rw [asSample]
  simp only [sample,startLayer,finishLayer,wave,yz0,mul_one,(readout _ _).2]
  have cp : star ((p:ℂ)*star (p:ℂ)) * (bc p 1 * star (ac p)) =
      ((p^4 * A p : ℝ):ℂ) * ((B p:ℂ)+Complex.I) := by
    simp [ac,bc]
    ring
  have pp := (bounds hp).1
  have ap := (constants hp).1
  rw [delta,cp,Complex.arg_ofReal_mul (by positivity) _,
      phaseSlope _ (by simpa using (constants hp).2.1)]
  simp [clk]

theorem lineAngle (p : ℝ) {R : ℝ} (hr : 0 < R) {u : ℂ} (hu : 0 < u.re) :
    (view (startLayer p R) (finishLayer p R u)).line =
      Real.arctan (-u.im / u.re) := by
  rw [asSample]
  simp only [sample,startLayer,finishLayer,wave,x0,mul_one,(readout _ _).1]
  have cp : star (u*(R:ℂ)) * R = ((R^2:ℝ):ℂ) * star u := by
    simp
    ring
  rw [delta,cp,Complex.arg_ofReal_mul (by positivity) _,
      phaseSlope _ (by simpa [Complex.star_def] using hu)]
  simp

/-- Face and edge shares of the optical channel, separately from Psi phase current. -/
def portion (f : Bool) (q n : Layer) :=
  ∑ d : C19Neighbor, if c19Coord 0 d = 1 then
    if decide (d.val < 6) = f then localPower grid (push grid dt n q) q n 0 d
    else 0 else 0

theorem parts (f : Bool) (p R : ℝ) (u : ℂ) :
    portion f (startLayer p R) (finishLayer p R u) =
      (if f then 2 else 4) * (-4 * R ^ 2 * u.im) := by
  rw [portion,← cut_weight 0 f,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : c19Coord 0 d = 1
  · rw [ite_eq_left h,ite_eq_left h,flux p R u d h]
    by_cases k : decide (d.val < 6) = f <;> simp [TransportSplit.weight,k]
    ring
  · simp [h]

theorem fractions (p : ℝ) {R : ℝ} (hr : 0 < R) {u : ℂ} (hu : u.im < 0) :
    let q := startLayer p R
    let n := finishLayer p R u
    let E := (view q n).energy
    portion true q n / E = 1/3 ∧ portion false q n / E = 2/3 ∧
    portion true q n / E ≠ 6/19 ∧ portion false q n / E ≠ 13/19 := by
  have total (q n : Layer) :
      portion true q n + portion false q n = (view q n).energy := by
    rw [asSample]
    simp only [portion,sample]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : d.val < 6 <;> simp [h]
  have e := total (startLayer p R) (finishLayer p R u)
  have h := powerPos p hr hu
  dsimp only
  rw [parts,parts] at e ⊢
  simp only [Bool.false_eq_true,↓reduceIte] at e ⊢
  rw [div_eq_iff h.ne',div_eq_iff h.ne', Ne, Ne, div_eq_iff h.ne', div_eq_iff h.ne']
  constructor
  · linarith
  refine ⟨by linarith,?_,?_⟩ <;> intro k <;> linarith

/-- Four matter samples available to the receiver. -/
def taps (q n : Layer) (i : Site) : ℂ × ℂ × ℂ × ℂ :=
  (q.psi i 0, n.psi i 0, n.psi i 1, (push grid dt q n).psi (grid.neighbor i 0) 0)

theorem sameTaps (q : Layer) (a b z w : ℂ)
    (hz : Complex.normSq z = Complex.normSq w) (i : Site) :
    taps q (wave a b z) i = taps q (wave a b w) i := by
  simp only [taps,push,stepVector,materialForce,hz]
  rfl

/-- Joint free-history, illumination and face-current hypotheses. -/
def wellLit (q n : Layer) : Prop :=
  Clump.Free grid dt (freePath q n) ∧ freePath q n 1 = (q,n) ∧
  faces q ∧ faces n ∧ n.psi 0 0 ≠ 0 ∧ valid (view q n) ∧
  (∀ i, density (q.chi i) < density (n.chi i) ∧ density (n.chi i) < chi0^2) ∧
  portion true q n / (view q n).energy = 1/3 ∧
  portion false q n / (view q n).energy = 2/3 ∧
  portion true q n / (view q n).energy ≠ 6/19 ∧
  portion false q n / (view q n).energy ≠ 13/19

theorem active {p R : ℝ} (hp : p ∈ domain) (hr : 0 < R)
    (small : 20 * R ^ 2 < 9 * chi0 ^ 2) {u : ℂ} (re : 0 < u.re) (im : u.im < 0)
    (size : Complex.normSq u = 10 / 9) :
    wellLit (startLayer p R) (finishLayer p R u) := by
  have pp := (bounds hp).1
  have ap := (constants hp).1
  have nz : ac p ≠ 0 := by simp [ac,ap.ne',pp.ne']
  have nr : (R:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have nu := Complex.normSq_pos.mp (show 0 < Complex.normSq u by rw [size]; norm_num)
  refine ⟨live _ _,nextLayer _ _,flowing (by exact_mod_cast pp.ne') nr,
    flowing nz (mul_ne_zero nu nr),?_,⟨?_,?_,powerPos p hr im⟩,?_,fractions p hr im⟩
  · simpa [finishLayer,wave,vec,yz0] using nz
  · rw [beatClock hp]
    exact (constants hp).2.2
  · rw [lineAngle p hr re]
    exact Real.arctan_pos.mpr (div_pos (neg_pos.mpr im) re)
  · intro i
    simp only [startLayer,finishLayer,chiDensity,map_mul,size,Complex.normSq_ofReal]
    constructor <;> nlinarith [sq_pos_of_pos hr]

/-- Directions with nonzero phase current at the selected site. -/
def occupied (q : Layer) (i : Site) := Finset.univ.filter fun d : C19Neighbor =>
  phaseInflow (c19Weight d) (crossAreaField q i)
    (crossAreaField q (grid.neighbor i d)) ≠ 0

theorem support {a b z : ℂ} (h : faces (wave a b z)) (i : Site) :
    occupied (wave a b z) i = Finset.univ.filter (fun d : C19Neighbor => d.val < 6) := by
  have h0 := h.1 i 0 0 (by decide) (by decide)
  rw [hop,quarter_current] at h0
  have nz : density (crossAreaField (wave a b z) i) ≠ 0 := by
    intro k
    simp [k] at h0
  ext d
  simp only [occupied,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases hd : d.val < 6
  · have im : (quarter d).im ≠ 0 := by
      fin_cases d <;> norm_num [quarter,TransportSplit.turn,c19Coord] at *
    rw [hop,quarter_current,GeometryAudit.face_neighbor_weight d hd]
    exact iff_of_true (by unfold chi0; exact mul_ne_zero (by norm_num) (mul_ne_zero im nz)) hd
  · rw [h.2 i d (le_of_not_gt hd)]
    simp [hd]

/-- Ratios by counting current-carrying bonds and including the center once. -/
def counted (q : Layer) (i : Site) : Prop :=
  let total : ℝ := 1 + Fintype.card C19Neighbor
  let cnt : ℝ := (occupied q i).card
  cnt / total = 6/19 ∧ (total - cnt) / total = 13/19

theorem counts {a b z : ℂ} (h : faces (wave a b z)) (i : Site) :
    counted (wave a b z) i := by
  unfold counted
  rw [support h]
  have c : (Finset.univ.filter (fun d : C19Neighbor => d.val < 6)).card = 6 := by decide
  norm_num [c, C19Neighbor]

/-- First complex multiplier used for the indistinguishable records. -/
def low : ℂ := ⟨1, -1 / 3⟩

/-- Second complex multiplier used for the indistinguishable records. -/
def high : ℂ := ⟨1 / 3, -1⟩

/-- Common launch radius for the two multiplier examples. -/
def radius : ℝ := Real.sqrt (722 / 5)

/-- Two exact local tests for each allowed material loading. -/
theorem combined {p : ℝ} (hp : p ∈ domain) :
    let q := startLayer p radius
    let n := finishLayer p radius low
    let m := finishLayer p radius high
    wellLit q n ∧ wellLit q m ∧
    (∀ i, counted q i ∧ counted n i ∧ counted m i ∧
      density (n.chi i) = density (m.chi i) ∧ taps q n i = taps q m i ∧
      pickup q n i = pickup q m i) ∧
    (view q n).clock = clk p ∧ (view q m).clock = clk p ∧
    frequency (view q n) < Real.pi/4 / clk p ∧
    Real.pi/4 / clk p < frequency (view q m) := by
  have hr : 0 < radius := by unfold radius; positivity
  have sm : 20*radius^2 < 9*chi0^2 := by
    rw [radius,Real.sq_sqrt (by norm_num)]
    norm_num [chi0]
  have l : Complex.normSq low = 10/9 := by norm_num [low,Complex.normSq_apply]
  have h : Complex.normSq high = 10/9 := by norm_num [high,Complex.normSq_apply]
  have eq : Complex.normSq (low*radius) = Complex.normSq (high*radius) := by
    rw [map_mul,map_mul,l,h]
  have f := active hp hr sm (u := low) (by norm_num [low]) (by norm_num [low]) l
  have g := active hp hr sm (u := high) (by norm_num [high]) (by norm_num [high]) h
  refine ⟨f,g,?_,beatClock hp _ _,beatClock hp _ _,?_,?_⟩
  · intro i
    refine ⟨counts f.2.2.1 i,counts f.2.2.2.1 i,counts g.2.2.2.1 i,?_,
      sameTaps _ _ _ _ _ eq i,samePickup _ _ _ _ _ eq i⟩
    simp only [finishLayer,chiDensity,eq]
  · rw [frequency,beatClock hp,lineAngle p hr (by norm_num [low]),← Real.arctan_one]
    exact div_lt_div_of_pos_right (Real.arctan_strictMono (by norm_num [low])) (constants hp).2.2
  · rw [frequency,beatClock hp,lineAngle p hr (by norm_num [high]),← Real.arctan_one]
    exact div_lt_div_of_pos_right (Real.arctan_strictMono (by norm_num [high])) (constants hp).2.2

/-- Even an arbitrary decoder of all the pickup inputs across space, with the
clock and the full two-layer density maps, cannot always return the frequency. -/
def observed (q n : Layer) :=
  ((view q n).clock, fun i => (density (q.chi i), density (n.chi i), taps q n i))

theorem noDecoder :
    ¬ ∃ decode : (ℝ × (Site → ℝ × ℝ × ℂ × ℂ × ℂ × ℂ)) → ℝ,
      ∀ q n : Layer, wellLit q n → (∀ i, counted q i ∧ counted n i) →
        decode (observed q n) = frequency (view q n) := by
  rintro ⟨decode, ok⟩
  obtain ⟨ha,hb,allSites,ca,cb,lt,gt⟩ :=
    combined (p := 1/16) (by norm_num [domain])
  have obs : observed (startLayer (1/16) radius) (finishLayer (1/16) radius low) =
      observed (startLayer (1/16) radius) (finishLayer (1/16) radius high) := by
    unfold observed
    rw [ca,cb]
    congr 1
    funext i
    rw [(allSites i).2.2.2.1,(allSites i).2.2.2.2.1]
  have eq := congrArg decode obs
  rw [ok _ _ ha (fun i => ⟨(allSites i).1,(allSites i).2.1⟩),
      ok _ _ hb (fun i => ⟨(allSites i).1,(allSites i).2.2.1⟩)] at eq
  exact (lt.trans gt).ne eq

end
end C19Pulse.Station.FacePickup

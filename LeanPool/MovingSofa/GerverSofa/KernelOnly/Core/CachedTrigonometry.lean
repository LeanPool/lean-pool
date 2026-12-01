/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MovingSofa.GerverSofa.KernelOnly.Core.Bundle004
public import LeanPool.MovingSofa.GerverSofa.KernelOnly.Core.SparseJacobian

/-!
# Reuse exact trigonometric intervals in sparse derivatives
-/

@[expose] public section

namespace GerverSofa.PartALeanCert.SparseJacobian

open LeanCert.Core LeanCert.Engine

/-- A pair of exact Taylor intervals verified at one input interval. -/
structure TrigEntry (depth : ℕ) where
  /-- Interval at which both polynomials were evaluated. -/
  input : IntervalRat
  /-- Exact sine interval. -/
  sine : IntervalRat
  /-- Exact cosine interval. -/
  cosine : IntervalRat
  /-- The sine enclosure is the same as the Taylor evaluator's result. -/
  sine_eq : sine = input.sinComputable depth
  /-- The cosine enclosure is the same as the Taylor evaluator's result. -/
  cosine_eq : cosine = input.cosComputable depth

/-- Look up a sine interval, with exact Taylor evaluation on a cache miss. -/
def cachedSine {depth : ℕ} (input : IntervalRat) : List (TrigEntry depth) → IntervalRat
  | [] => input.sinComputable depth
  | first :: rest => if input = first.input then first.sine else cachedSine input rest

/-- Look up a cosine interval, with exact Taylor evaluation on a cache miss. -/
def cachedCosine {depth : ℕ} (input : IntervalRat) : List (TrigEntry depth) → IntervalRat
  | [] => input.cosComputable depth
  | first :: rest => if input = first.input then first.cosine else cachedCosine input rest

private theorem cachedSine_eq {depth : ℕ} (input : IntervalRat) (entries : List (TrigEntry depth)) :
    cachedSine input entries = input.sinComputable depth := by
  induction entries with
  | nil => rfl
  | cons first rest inductionHypothesis =>
    unfold cachedSine
    split
    · rename_i equal
      rw [equal, first.sine_eq]
    · exact inductionHypothesis

private theorem cachedCosine_eq {depth : ℕ} (input : IntervalRat)
    (entries : List (TrigEntry depth)) :
    cachedCosine input entries = input.cosComputable depth := by
  induction entries with
  | nil => rfl
  | cons first rest inductionHypothesis =>
    unfold cachedCosine
    split
    · rename_i equal
      rw [equal, first.cosine_eq]
    · exact inductionHypothesis

/-- Only visit derivatives when needed. Reuse the trigonometric intervals while computing values. -/
def cachedValue (environment : IntervalEnv) (index : ℕ) (configuration : EvalConfig)
    (entries : List (TrigEntry configuration.taylorDepth)) : Expr → IntervalRat
  | .add left right => (cachedValue environment index configuration entries left).add
      (cachedValue environment index configuration entries right)
  | .mul left right => (cachedValue environment index configuration entries left).mulFast
      (cachedValue environment index configuration entries right)
  | .neg inner => (cachedValue environment index configuration entries inner).neg
  | .sin inner => cachedSine (cachedValue environment index configuration entries inner) entries
  | .cos inner => cachedCosine (cachedValue environment index configuration entries inner) entries
  | other => (Optimization.evalWithDerivCore other environment index configuration).val

private theorem cachedValue_eq (environment : IntervalEnv) (index : ℕ) (configuration : EvalConfig)
    (entries : List (TrigEntry configuration.taylorDepth)) (expression : Expr) :
    cachedValue environment index configuration entries expression =
      (Optimization.evalWithDerivCore expression environment index configuration).val := by
  induction expression with
  | add _ _ left right => simp only [cachedValue, left, right]; rfl
  | mul _ _ left right => simp only [cachedValue, left, right, IntervalRat.mulFast_eq_mul]; rfl
  | neg _ inner => simp only [cachedValue, inner]; rfl
  | sin _ inner => simp only [cachedValue, cachedSine_eq, inner]; rfl
  | cos _ inner => simp only [cachedValue, cachedCosine_eq, inner]; rfl
  | _ => rfl

/-- Compute an exact sparse derivative using the previously evaluated Taylor intervals. -/
def derivativeCached (environment : IntervalEnv) (index : ℕ) (configuration : EvalConfig)
    (entries : List (TrigEntry configuration.taylorDepth)) : Expr → Option IntervalRat
  | .const _ | .namedConst _ => none
  | .var coordinate => if coordinate = index then some (IntervalRat.singleton 1) else none
  | .add left right =>
    add (derivativeCached environment index configuration entries left)
      (derivativeCached environment index configuration entries right)
  | .mul left right =>
    let valueLeft := cachedValue environment index configuration entries left
    let valueRight := cachedValue environment index configuration entries right
    add ((derivativeCached environment index configuration entries left).map (·.mulFast valueRight))
      ((derivativeCached environment index configuration entries right).map (valueLeft.mulFast ·))
  | .neg inner =>
    (derivativeCached environment index configuration entries inner).map IntervalRat.neg
  | .exp inner =>
    let value := cachedValue environment index configuration entries inner
    (derivativeCached environment index configuration entries inner).map
      ((value.expComputable configuration.taylorDepth).mulFast ·)
  | .sin inner =>
    let value := cachedValue environment index configuration entries inner
    (derivativeCached environment index configuration entries inner).map
      ((cachedCosine value entries).mulFast ·)
  | .cos inner =>
    let value := cachedValue environment index configuration entries inner
    (derivativeCached environment index configuration entries inner).map
      ((cachedSine value entries).neg.mulFast ·)
  | other => some (Optimization.derivIntervalCoreN other environment index configuration)

/-- Reading the derivative with the cache gives the original sparse derivative. -/
theorem derivativeCached_eq (environment : IntervalEnv) (index : ℕ) (configuration : EvalConfig)
    (entries : List (TrigEntry configuration.taylorDepth)) (expression : Expr) :
    derivativeCached environment index configuration entries expression =
      derivative environment index configuration expression := by
  induction expression with
  | add _ _ left right =>
    simp only [derivativeCached, derivative, left, right]
  | mul _ _ left right =>
    simp only [derivativeCached, derivative, left, right, cachedValue_eq,
      IntervalRat.mulFast_eq_mul]
  | neg _ inner =>
    simp only [derivativeCached, derivative, inner]
  | exp _ inner =>
    simp only [derivativeCached, derivative, inner, cachedValue_eq, IntervalRat.mulFast_eq_mul]
  | sin _ inner =>
    simp only [derivativeCached, derivative, inner, cachedValue_eq, cachedCosine_eq,
      IntervalRat.mulFast_eq_mul]
  | cos _ inner =>
    simp only [derivativeCached, derivative, inner, cachedValue_eq, cachedSine_eq,
      IntervalRat.mulFast_eq_mul]
  | _ => rfl

end GerverSofa.PartALeanCert.SparseJacobian

namespace GerverSofa.PartALeanCert.SparseJacobian.GerverTrig

open LeanCert.Core LeanCert.Engine

/-- Read a nonnegative integer from base-10³⁵ chunks. -/
def fromChunks (digits : List ℕ) : ℕ :=
  digits.foldl (fun acc next => acc * 10 ^ 35 + next) 0

/-- Exact lower endpoint of the `phiInput` interval. -/
def phiInputLower : ℚ :=
  Rat.mk' (((1958868239504182093160893749 : ℕ) : ℤ)) 50000000000000000000000000000
    (by decide) (by decide +kernel)

/-- Exact upper endpoint of the `phiInput` interval. -/
def phiInputUpper : ℚ :=
  Rat.mk' (((78354729580167283726435751 : ℕ) : ℤ)) 2000000000000000000000000000
    (by decide) (by decide +kernel)

/-- Cached interval for `phiInput` in the full Jacobian. -/
def phiInput : IntervalRat :=
  ⟨phiInputLower, phiInputUpper, by decide +kernel⟩

/-- Exact lower endpoint of the `phiSine` interval. -/
def phiSineLower : ℚ :=
  Rat.mk' ((((fromChunks [
    320191491967265573299485989,
    93256458762401047215486481839485294,
    66387420606013932458366418942019752,
    75158597834282975620530000652601944,
    81258519302743687820429638412903277,
    26525331629470118664578696517478146,
    37125905076490006801321755179098797,
    2827449942997481909038311980967274,
    67920596204294099517629508606394249
  ]) : ℕ) : ℤ)) (fromChunks [
    8174960640000000000000000000,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0
  ])
    (by decide) (by decide +kernel)

/-- Exact upper endpoint of the `phiSine` interval. -/
def phiSineUpper : ℚ :=
  Rat.mk' ((((fromChunks [
    320191491967265573299622687,
    53013595983521471973089342170075396,
    64210432087316798696539851495592012,
    18605199481029466524389064552432920,
    91322680546566024998863058319218327,
    25520274592961360039367904724384559,
    37639720591938304020705346465799237,
    90794994241578641575695128019032725,
    32079403795705900482370491393605751
  ]) : ℕ) : ℤ)) (fromChunks [
    8174960640000000000000000000,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0
  ])
    (by decide) (by decide +kernel)

/-- Cached interval for `phiSine` in the full Jacobian. -/
def phiSine : IntervalRat :=
  ⟨phiSineLower, phiSineUpper, by decide +kernel⟩

/-- Exact lower endpoint of the `phiCosine` interval. -/
def phiCosineLower : ℚ :=
  Rat.mk' ((((fromChunks [
    8168687708195300209523548508,
    262084693744252290618237845077936,
    59630898042252737007119539862573770,
    85670741929566438838418210096502502,
    68746015112854582979695067224582614,
    601569332966945250398739051546917,
    36111245854814052753836553329544049,
    75810951854582975130593161890447049,
    87296345979597779517629508606394249
  ]) : ℕ) : ℤ)) (fromChunks [
    8174960640000000000000000000,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0
  ])
    (by decide) (by decide +kernel)

/-- Exact upper endpoint of the `phiCosine` interval. -/
def phiCosineUpper : ℚ :=
  Rat.mk' ((((fromChunks [
    8168687708195300209523685201,
    51466733258999157794562262879739361,
    83044118018001634139480470724425976,
    3124995890782157382952812227479795,
    79691021612686864121793062218595028,
    61848622605893783127624967686605586,
    37563139673860619382511127033019145,
    95717533889869613908008887710180867,
    61214949413130194370370491393605751
  ]) : ℕ) : ℤ)) (fromChunks [
    8174960640000000000000000000,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0
  ])
    (by decide) (by decide +kernel)

/-- Cached interval for `phiCosine` in the full Jacobian. -/
def phiCosine : IntervalRat :=
  ⟨phiCosineLower, phiCosineUpper, by decide +kernel⟩

/-- Exact lower endpoint of the `thetaInput` interval. -/
def thetaInputLower : ℚ :=
  Rat.mk' (((34065075469136244723692787727 : ℕ) : ℤ)) 50000000000000000000000000000
    (by decide) (by decide +kernel)

/-- Exact upper endpoint of the `thetaInput` interval. -/
def thetaInputUpper : ℚ :=
  Rat.mk' (((34065075469136244723692787983 : ℕ) : ℤ)) 50000000000000000000000000000
    (by decide) (by decide +kernel)

/-- Cached interval for `thetaInput` in the full Jacobian. -/
def thetaInput : IntervalRat :=
  ⟨thetaInputLower, thetaInputUpper, by decide +kernel⟩

/-- Exact lower endpoint of the `thetaSine` interval. -/
def thetaSineLower : ℚ :=
  Rat.mk' ((((fromChunks [
    1515467,
    10063860960057925900960894489197103,
    66168917845173991972096672824527974,
    53183908241597557284573812277137549,
    69640192145790299690329009864755874,
    48003263610387117627231916521224306,
    49002445145814704036244459302136418,
    52127853237031002786897475766547098,
    81067701652781485466240570252843736,
    13145612862570953840168193731560193
  ]) : ℕ) : ℤ)) (fromChunks [
    2406250,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0
  ])
    (by decide) (by decide +kernel)

/-- Exact upper endpoint of the `thetaSine` interval. -/
def thetaSineUpper : ℚ :=
  Rat.mk' ((((fromChunks [
    5845373,
    10928995235501331264236167522763103,
    2827494537651899868515205360977465,
    59035800219581348449874311656188945,
    85789624445699996804775633486439122,
    59044586474521916916533288165489581,
    82103179922346046789035128073019526,
    33880376764493741963357186245379313,
    20795421034628556058786371881888446,
    35009778958654892330779824178267827
  ]) : ℕ) : ℤ)) (fromChunks [
    9281250,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0
  ])
    (by decide) (by decide +kernel)

/-- Cached interval for `thetaSine` in the full Jacobian. -/
def thetaSine : IntervalRat :=
  ⟨thetaSineLower, thetaSineUpper, by decide +kernel⟩

/-- Exact lower endpoint of the `thetaCosine` interval. -/
def thetaCosineLower : ℚ :=
  Rat.mk' ((((fromChunks [
    50464715,
    64732670758294711200924782925221777,
    98385684290077839487301182380997546,
    53610107900326691496911028225237884,
    82456569428218072679478834100193025,
    10063572333607529684946179543893525,
    13470787246553804150266810892380951,
    21872306604849333638776947219394501,
    54380505433679613411774213979274707,
    18467897289415753684541230752125211
  ]) : ℕ) : ℤ)) (fromChunks [
    64968750,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0
  ])
    (by decide) (by decide +kernel)

/-- Exact upper endpoint of the `thetaCosine` interval. -/
def thetaCosineUpper : ℚ :=
  Rat.mk' ((((fromChunks [
    151394147,
    8534174455720092134237275166603186,
    16840640244550300415844583544502225,
    12894405273196777971379918291978794,
    4506348409732893778736073442501460,
    54756683995003484397907923306619480,
    27034357940592422468567779837099716,
    93382309438500237515411019035358590,
    70067448925761052854406226725970958,
    16662408131752738946376307743624367
  ]) : ℕ) : ℤ)) (fromChunks [
    194906250,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0
  ])
    (by decide) (by decide +kernel)

/-- Cached interval for `thetaCosine` in the full Jacobian. -/
def thetaCosine : IntervalRat :=
  ⟨thetaCosineLower, thetaCosineUpper, by decide +kernel⟩

/-- Exact lower endpoint of the `etaInput` interval. -/
def etaInputLower : ℚ :=
  Rat.mk' (((44474740870608585276307212017 : ℕ) : ℤ)) 50000000000000000000000000000
    (by decide) (by decide +kernel)

/-- Exact upper endpoint of the `etaInput` interval. -/
def etaInputUpper : ℚ :=
  Rat.mk' (((44474740870608587776307212273 : ℕ) : ℤ)) 50000000000000000000000000000
    (by decide) (by decide +kernel)

/-- Cached interval for `etaInput` in the full Jacobian. -/
def etaInput : IntervalRat :=
  ⟨etaInputLower, etaInputUpper, by decide +kernel⟩

/-- Exact lower endpoint of the `etaSine` interval. -/
def etaSineLower : ℚ :=
  Rat.mk' ((((fromChunks [
    50464715,
    67030536116960140322895629400942777,
    62809145236700557323210904616674083,
    3998159701527047864350336713655997,
    48772477919508938158243888925739049,
    85589032778862507796065820479243490,
    95333264316105385148079429867168206,
    70254532318534439970587147833422747,
    89754962979828876855175727680744792,
    27196692661224524306553439194131941
  ]) : ℕ) : ℤ)) (fromChunks [
    64968750,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0
  ])
    (by decide) (by decide +kernel)

/-- Exact upper endpoint of the `etaSine` interval. -/
def etaSineUpper : ℚ :=
  Rat.mk' ((((fromChunks [
    16821572,
    18935248922107409779011936861546892,
    71376476958348548561460683376481257,
    85061682616827543129062393687586261,
    19405532908626417149486715056543736,
    30904983944941244570869968909097209,
    84428116516805737364712773753692006,
    7330986321138140492228688272409182,
    66949715050890374381608090773085069,
    24267769112925158564482186935289353
  ]) : ℕ) : ℤ)) (fromChunks [
    21656250,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0
  ])
    (by decide) (by decide +kernel)

/-- Cached interval for `etaSine` in the full Jacobian. -/
def etaSine : IntervalRat :=
  ⟨etaSineLower, etaSineUpper, by decide +kernel⟩

/-- Exact lower endpoint of the `etaCosine` interval. -/
def etaCosineLower : ℚ :=
  Rat.mk' ((((fromChunks [
    17536119,
    10084661563291164598531904096705187,
    46246089116201486859339585521089185,
    47186683144289407157503065803807234,
    2736998198785441838380689680013748,
    14445096024031011027047707460337333,
    8143972684978169436762250440322623,
    64373987713694619207980776799913826,
    80013137739028021233752253233721137,
    37578161140524796131380045368913689
  ]) : ℕ) : ℤ)) (fromChunks [
    27843750,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0
  ])
    (by decide) (by decide +kernel)

/-- Exact upper endpoint of the `etaCosine` interval. -/
def etaCosineUpper : ℚ :=
  Rat.mk' ((((fromChunks [
    40917612,
    13306087550417405412114869598177685,
    61426539310448489769736824177739239,
    65005504077220973363480503874133275,
    7758904769637556336167078526384687,
    13681138997322924765112313260520347,
    95053470579008545798388028033874490,
    59531717903887874867560469954283919,
    81699651147333165609137637996749039,
    36339657338775475693446560805868059
  ]) : ℕ) : ℤ)) (fromChunks [
    64968750,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0
  ])
    (by decide) (by decide +kernel)

/-- Cached interval for `etaCosine` in the full Jacobian. -/
def etaCosine : IntervalRat :=
  ⟨etaCosineLower, etaCosineUpper, by decide +kernel⟩

/-- Exact lower endpoint of the `tauInput` interval. -/
def tauInputLower : ℚ :=
  Rat.mk' (((3063237924009625916273564249 : ℕ) : ℤ)) 2000000000000000000000000000
    (by decide) (by decide +kernel)

/-- Exact upper endpoint of the `tauInput` interval. -/
def tauInputUpper : ℚ :=
  Rat.mk' (((76580948100240650406839106251 : ℕ) : ℤ)) 50000000000000000000000000000
    (by decide) (by decide +kernel)

/-- Cached interval for `tauInput` in the full Jacobian. -/
def tauInput : IntervalRat :=
  ⟨tauInputLower, tauInputUpper, by decide +kernel⟩

/-- Exact lower endpoint of the `tauSine` interval. -/
def tauSineLower : ℚ :=
  Rat.mk' ((((fromChunks [
    27822383,
    39292601818031452402622978687728903,
    38970945000507503648122650927477903,
    69476662625930791291279624486197360,
    56124412275420953602991918245391930,
    52899540562556606508030739850561998,
    78047214983164602784752394541057797,
    62909855508282933504913871496950963,
    23810432119305225268788239903867633,
    38567935862017028847005728175824107
  ]) : ℕ) : ℤ)) (fromChunks [
    27843750,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0
  ])
    (by decide) (by decide +kernel)

/-- Exact upper endpoint of the `tauSine` interval. -/
def tauSineUpper : ℚ :=
  Rat.mk' ((((fromChunks [
    9274178,
    39628007903092105676910274471642625,
    8460682123929382678966274409151638,
    2525267524709556731345482139467976,
    38852543140445848589701338604826101,
    95812158128401783022006918391741233,
    18238086367602360448440440499288897,
    27346283579310163722933960955767787,
    3936496585231591577070586698710788,
    87144021379327657050998090608058631
  ]) : ℕ) : ℤ)) (fromChunks [
    9281250,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0
  ])
    (by decide) (by decide +kernel)

/-- Cached interval for `tauSine` in the full Jacobian. -/
def tauSine : IntervalRat :=
  ⟨tauSineLower, tauSineUpper, by decide +kernel⟩

/-- Exact lower endpoint of the `tauCosine` interval. -/
def tauCosineLower : ℚ :=
  Rat.mk' ((((fromChunks [
    40388,
    15780304261501021507681257122839594,
    58410858435645254869378236303040131,
    61978945724661011746312555278703146,
    28899189191944818645637495334759181,
    27962745849574308028529813434567295,
    22571121116919363213350801237568330,
    60283174409494608053608437502590864,
    86600895734459452651972972822434061,
    84848580957852482549889101043549041
  ]) : ℕ) : ℤ)) (fromChunks [
    1031250,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0
  ])
    (by decide) (by decide +kernel)

/-- Exact upper endpoint of the `tauCosine` interval. -/
def tauCosineUpper : ℚ :=
  Rat.mk' ((((fromChunks [
    1090632,
    5659636967863010604568293350439534,
    58428238055044706927599558776990465,
    23781803431995170938158942718107700,
    84080332136460093039771740728331505,
    34598883984711842144516491544529454,
    68808892097483108729150825208058316,
    38997552012719541411474119385775894,
    31372171644725255166487518259636639,
    7525814137982971152994271824175893
  ]) : ℕ) : ℤ)) (fromChunks [
    27843750,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0
  ])
    (by decide) (by decide +kernel)

/-- Cached interval for `tauCosine` in the full Jacobian. -/
def tauCosine : IntervalRat :=
  ⟨tauCosineLower, tauCosineUpper, by decide +kernel⟩

/-- Certified Taylor data for the phi switch angle. -/
def phiEntry : TrigEntry cfg.taylorDepth :=
  ⟨phiInput, phiSine, phiCosine, by decide +kernel, by decide +kernel⟩

/-- Certified Taylor data for the theta switch angle. -/
def thetaEntry : TrigEntry cfg.taylorDepth :=
  ⟨thetaInput, thetaSine, thetaCosine, by decide +kernel, by decide +kernel⟩

/-- Certified Taylor data for the eta switch angle. -/
def etaEntry : TrigEntry cfg.taylorDepth :=
  ⟨etaInput, etaSine, etaCosine, by decide +kernel, by decide +kernel⟩

/-- Certified Taylor data for the tau switch angle. -/
def tauEntry : TrigEntry cfg.taylorDepth :=
  ⟨tauInput, tauSine, tauCosine, by decide +kernel, by decide +kernel⟩

/-- Exact Taylor intervals for the four switch angles in the full Jacobian. -/
def gerverTrigEntries : List (TrigEntry cfg.taylorDepth) :=
  [phiEntry, thetaEntry, etaEntry, tauEntry]

end GerverSofa.PartALeanCert.SparseJacobian.GerverTrig

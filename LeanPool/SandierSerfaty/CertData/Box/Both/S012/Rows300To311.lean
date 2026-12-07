/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 300–311

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_300_0 : bothSeg evalE (oGrid.idx 300) (oGrid.dm 300) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 300) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1631342153329702591820772717968595366538988457368136237488543991037567541608⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_300_400 : bothSeg evalE (oGrid.idx 300) (oGrid.dm 300) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 300) oGrid.kl oGrid.kr 400 400 ⟨false,
  1631342153329702591820772717968595366538988457368136237488543991037567541608⟩ ⟨false, 0⟩ ⟨false,
  2627627418791146374081211783902636284178763769003339719015307637758767014292⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_300_800 : bothSeg evalE (oGrid.idx 300) (oGrid.dm 300) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 300) oGrid.kl oGrid.kr 400 800 ⟨false,
  2627627418791146374081211783902636284178763769003339719015307637758767014292⟩ ⟨false, 0⟩ ⟨false,
  2963426212735826136990264250873559464877237372477713077463749982424063813246⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_300_1200 : bothSeg evalE (oGrid.idx 300) (oGrid.dm 300) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 300) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2963426212735826136990264250873559464877237372477713077463749982424063813246⟩ ⟨false, 0⟩ ⟨false,
  2957057966749247438668432478171112877679234811242144475315611308608183563420⟩ ⟨false,
  32351246461340804503233323423840335096979023258404028911185416693949350038⟩ = true := by
  decide +kernel

theorem b_300_1600 : bothSeg evalE (oGrid.idx 300) (oGrid.dm 300) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 300) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2957057966749247438668432478171112877679234811242144475315611308608183563420⟩ ⟨false,
  32351246461340804503233323423840335096979023258404028911185416693949350038⟩ ⟨false,
  2797604257065183723917300599336306359972510590432762496137634217990200951712⟩ ⟨false,
  191804956145404519254365202258646852803703244067786008089162507311931961746⟩ = true := by
  decide +kernel

theorem b_300_2000 : bothSeg evalE (oGrid.idx 300) (oGrid.dm 300) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 300) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2797604257065183723917300599336306359972510590432762496137634217990200951712⟩ ⟨false,
  191804956145404519254365202258646852803703244067786008089162507311931961746⟩ ⟨false,
  2788689998193046169697178962274469011292871419551655699220587986459611127694⟩ ⟨false,
  206099067271774094116012381427640274899941756332007544810795177007258208066⟩ = true := by
  decide +kernel

theorem b_300_2400 : bothLoop evalE (oGrid.idx 300) (oGrid.dm 300) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 300) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2788689998193046169697178962274469011292871419551655699220587986459611127694⟩ ⟨false,
  206099067271774094116012381427640274899941756332007544810795177007258208066⟩ = true := by
  decide +kernel

theorem o_row_300 : oGrid.row evalE 300 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_300_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_300_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_300_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_300_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_300_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_300_2000).1
    (bothLoop_sound b_300_2400).1))))))

theorem n_row_300 : nGrid.row evalE 300 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_300_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_300_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_300_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_300_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_300_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_300_2000).2 (bothLoop_sound b_300_2400).2))))))

theorem b_301_0 : bothSeg evalE (oGrid.idx 301) (oGrid.dm 301) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 301) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1624197155540209516934326869245032333123260152620885014384547285743460892912⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_301_400 : bothSeg evalE (oGrid.idx 301) (oGrid.dm 301) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 301) oGrid.kl oGrid.kr 400 400 ⟨false,
  1624197155540209516934326869245032333123260152620885014384547285743460892912⟩ ⟨false, 0⟩ ⟨false,
  2615940760921818104373741429273527280601207400158926772951098365823361777666⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_301_800 : bothSeg evalE (oGrid.idx 301) (oGrid.dm 301) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 301) oGrid.kl oGrid.kr 400 800 ⟨false,
  2615940760921818104373741429273527280601207400158926772951098365823361777666⟩ ⟨false, 0⟩ ⟨false,
  2949856061756325482343036337446784992724618559672567354576508135725582036416⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_301_1200 : bothSeg evalE (oGrid.idx 301) (oGrid.dm 301) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 301) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2949856061756325482343036337446784992724618559672567354576508135725582036416⟩ ⟨false, 0⟩ ⟨false,
  2943201776356014975015184971903820036821969887457990910530535705599113672326⟩ ⟨false,
  32299637019008228403755439991126812281336300537636571800802484701762623472⟩ = true := by
  decide +kernel

theorem b_301_1600 : bothSeg evalE (oGrid.idx 301) (oGrid.dm 301) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 301) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2943201776356014975015184971903820036821969887457990910530535705599113672326⟩ ⟨false,
  32299637019008228403755439991126812281336300537636571800802484701762623472⟩ ⟨false,
  2783730942378869271294700848811876327960246235670338684761302792449036922348⟩ ⟨false,
  191770470996153932124239563083070521143059952325288797570035397851839373450⟩ = true := by
  decide +kernel

theorem b_301_2000 : bothSeg evalE (oGrid.idx 301) (oGrid.dm 301) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 301) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2783730942378869271294700848811876327960246235670338684761302792449036922348⟩ ⟨false,
  191770470996153932124239563083070521143059952325288797570035397851839373450⟩ ⟨false,
  2775023202929222226630154821633264965812081582756511659332061338424151183098⟩ ⟨false,
  205922395150431875464002977606912881229306751908949524494882504199434322440⟩ = true := by
  decide +kernel

theorem b_301_2400 : bothLoop evalE (oGrid.idx 301) (oGrid.dm 301) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 301) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2775023202929222226630154821633264965812081582756511659332061338424151183098⟩ ⟨false,
  205922395150431875464002977606912881229306751908949524494882504199434322440⟩ = true := by
  decide +kernel

theorem o_row_301 : oGrid.row evalE 301 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_301_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_301_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_301_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_301_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_301_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_301_2000).1
    (bothLoop_sound b_301_2400).1))))))

theorem n_row_301 : nGrid.row evalE 301 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_301_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_301_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_301_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_301_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_301_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_301_2000).2 (bothLoop_sound b_301_2400).2))))))

theorem b_302_0 : bothSeg evalE (oGrid.idx 302) (oGrid.dm 302) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 302) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1617075383311142492807989733253980397054645493266020763229255696599891318028⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_302_400 : bothSeg evalE (oGrid.idx 302) (oGrid.dm 302) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 302) oGrid.kl oGrid.kr 400 400 ⟨false,
  1617075383311142492807989733253980397054645493266020763229255696599891318028⟩ ⟨false, 0⟩ ⟨false,
  2604291253070405649896532436719759407842366922182526974420095725626524881562⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_302_800 : bothSeg evalE (oGrid.idx 302) (oGrid.dm 302) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 302) oGrid.kl oGrid.kr 400 800 ⟨false,
  2604291253070405649896532436719759407842366922182526974420095725626524881562⟩ ⟨false, 0⟩ ⟨false,
  2936328754943035607396609516708406249693904382499492430969918064347294111600⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_302_1200 : bothSeg evalE (oGrid.idx 302) (oGrid.dm 302) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 302) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2936328754943035607396609516708406249693904382499492430969918064347294111600⟩ ⟨false, 0⟩ ⟨false,
  2929387106921599061149632005240638043816075395240802466203279188536858792198⟩ ⟨false,
  32251990369749911636834694704535438645789853602174005464426063706081578832⟩ = true := by
  decide +kernel

theorem b_302_1600 : bothSeg evalE (oGrid.idx 302) (oGrid.dm 302) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 302) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2929387106921599061149632005240638043816075395240802466203279188536858792198⟩ ⟨false,
  32251990369749911636834694704535438645789853602174005464426063706081578832⟩ ⟨false,
  2769903417686213156133643740342413514282479757616260374130357792139396580266⟩ ⟨false,
  191735679605135816652822959602759968179385491226716097537347460103543790764⟩ = true := by
  decide +kernel

theorem b_302_2000 : bothSeg evalE (oGrid.idx 302) (oGrid.dm 302) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 302) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2769903417686213156133643740342413514282479757616260374130357792139396580266⟩ ⟨false,
  191735679605135816652822959602759968179385491226716097537347460103543790764⟩ ⟨false,
  2761400432727210004980975216551748875079857961103622132955163280371158571424⟩ ⟨false,
  205746165332053145934789344697993452520310626121333482983461776724646063964⟩ = true := by
  decide +kernel

theorem b_302_2400 : bothLoop evalE (oGrid.idx 302) (oGrid.dm 302) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 302) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2761400432727210004980975216551748875079857961103622132955163280371158571424⟩ ⟨false,
  205746165332053145934789344697993452520310626121333482983461776724646063964⟩ = true := by
  decide +kernel

theorem o_row_302 : oGrid.row evalE 302 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_302_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_302_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_302_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_302_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_302_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_302_2000).1
    (bothLoop_sound b_302_2400).1))))))

theorem n_row_302 : nGrid.row evalE 302 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_302_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_302_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_302_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_302_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_302_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_302_2000).2 (bothLoop_sound b_302_2400).2))))))

theorem b_303_0 : bothSeg evalE (oGrid.idx 303) (oGrid.dm 303) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 303) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1609976782405924069472613651357023223565475552088786163116516591882894789412⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_303_400 : bothSeg evalE (oGrid.idx 303) (oGrid.dm 303) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 303) oGrid.kl oGrid.kr 400 400 ⟨false,
  1609976782405924069472613651357023223565475552088786163116516591882894789412⟩ ⟨false, 0⟩ ⟨false,
  2592678828449564956673409849212542197540283220837565273173424810518760874414⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_303_800 : bothSeg evalE (oGrid.idx 303) (oGrid.dm 303) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 303) oGrid.kl oGrid.kr 400 800 ⟨false,
  2592678828449564956673409849212542197540283220837565273173424810518760874414⟩ ⟨false, 0⟩ ⟨false,
  2922844234898840103123842553929257092079966108442286108395494556961676301514⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_303_1200 : bothSeg evalE (oGrid.idx 303) (oGrid.dm 303) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 303) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2922844234898840103123842553929257092079966108442286108395494556961676301514⟩ ⟨false, 0⟩ ⟨false,
  2915613802825567647670378119245688035064775519374899981591621744505088425354⟩ ⟨false,
  32208124802710898786475302193983084888908166229199564313675427695640264798⟩ = true := by
  decide +kernel

theorem b_303_1600 : bothSeg evalE (oGrid.idx 303) (oGrid.dm 303) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 303) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2915613802825567647670378119245688035064775519374899981591621744505088425354⟩ ⟨false,
  32208124802710898786475302193983084888908166229199564313675427695640264798⟩ ⟨false,
  2756121784935123671281136714241131163018935474454015593621584380806673709530⟩ ⟨false,
  191700142693154875175716707198539956934748211150083952283712791394054980622⟩ = true := by
  decide +kernel

theorem b_303_2000 : bothSeg evalE (oGrid.idx 303) (oGrid.dm 303) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 303) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2756121784935123671281136714241131163018935474454015593621584380806673709530⟩ ⟨false,
  191700142693154875175716707198539956934748211150083952283712791394054980622⟩ ⟨false,
  2747821756562735393272644183994679111360247427312019868456899359832132899024⟩ ⟨false,
  205569843825745512699865686909057709493956284022824876882227606716398295540⟩ = true := by
  decide +kernel

theorem b_303_2400 : bothLoop evalE (oGrid.idx 303) (oGrid.dm 303) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 303) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2747821756562735393272644183994679111360247427312019868456899359832132899024⟩ ⟨false,
  205569843825745512699865686909057709493956284022824876882227606716398295540⟩ = true := by
  decide +kernel

theorem o_row_303 : oGrid.row evalE 303 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_303_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_303_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_303_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_303_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_303_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_303_2000).1
    (bothLoop_sound b_303_2400).1))))))

theorem n_row_303 : nGrid.row evalE 303 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_303_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_303_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_303_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_303_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_303_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_303_2000).2 (bothLoop_sound b_303_2400).2))))))

theorem b_304_0 : bothSeg evalE (oGrid.idx 304) (oGrid.dm 304) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 304) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1602901286035526301918955364595009029017641440129903012750047545841855219830⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_304_400 : bothSeg evalE (oGrid.idx 304) (oGrid.dm 304) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 304) oGrid.kl oGrid.kr 400 400 ⟨false,
  1602901286035526301918955364595009029017641440129903012750047545841855219830⟩ ⟨false, 0⟩ ⟨false,
  2581103392046591736252991981196265744862056567452912768996507675015995475052⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_304_800 : bothSeg evalE (oGrid.idx 304) (oGrid.dm 304) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 304) oGrid.kl oGrid.kr 400 800 ⟨false,
  2581103392046591736252991981196265744862056567452912768996507675015995475052⟩ ⟨false, 0⟩ ⟨false,
  2909402424833601746830293486422706921267800401255227813140658826020831212562⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_304_1200 : bothSeg evalE (oGrid.idx 304) (oGrid.dm 304) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 304) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2909402424833601746830293486422706921267800401255227813140658826020831212562⟩ ⟨false, 0⟩ ⟨false,
  2901881507859646401773356787562736573991561343061517862012664784928375015358⟩ ⟨false,
  32168278346697282925637970877373534217306626709955582486557657990194059686⟩ = true := by
  decide +kernel

theorem b_304_1600 : bothSeg evalE (oGrid.idx 304) (oGrid.dm 304) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 304) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2901881507859646401773356787562736573991561343061517862012664784928375015358⟩ ⟨false,
  32168278346697282925637970877373534217306626709955582486557657990194059686⟩ ⟨false,
  2742385833740864211342548791373864247967559102079297094794766170823013412632⟩ ⟨false,
  191663952465479473356445967066245860241308867692176349704456272095555662412⟩ = true := by
  decide +kernel

theorem b_304_2000 : bothSeg evalE (oGrid.idx 304) (oGrid.dm 304) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 304) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2742385833740864211342548791373864247967559102079297094794766170823013412632⟩ ⟨false,
  191663952465479473356445967066245860241308867692176349704456272095555662412⟩ ⟨false,
  2734286895189410668610305225216406565824771244994985218518385681699244710744⟩ ⟨false,
  205393812359138904112222505984159044721393553550795451905811275523738256984⟩ = true := by
  decide +kernel

theorem b_304_2400 : bothLoop evalE (oGrid.idx 304) (oGrid.dm 304) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 304) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2734286895189410668610305225216406565824771244994985218518385681699244710744⟩ ⟨false,
  205393812359138904112222505984159044721393553550795451905811275523738256984⟩ = true := by
  decide +kernel

theorem o_row_304 : oGrid.row evalE 304 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_304_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_304_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_304_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_304_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_304_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_304_2000).1
    (bothLoop_sound b_304_2400).1))))))

theorem n_row_304 : nGrid.row evalE 304 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_304_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_304_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_304_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_304_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_304_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_304_2000).2 (bothLoop_sound b_304_2400).2))))))

theorem b_305_0 : bothSeg evalE (oGrid.idx 305) (oGrid.dm 305) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 305) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1595848836299620386803620918368577386992341676731362136703820762690309689814⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_305_400 : bothSeg evalE (oGrid.idx 305) (oGrid.dm 305) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 305) oGrid.kl oGrid.kr 400 400 ⟨false,
  1595848836299620386803620918368577386992341676731362136703820762690309689814⟩ ⟨false, 0⟩ ⟨false,
  2569564847924410508331067550606528394506733009768543143165782073462205364184⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_305_800 : bothSeg evalE (oGrid.idx 305) (oGrid.dm 305) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 305) oGrid.kl oGrid.kr 400 800 ⟨false,
  2569564847924410508331067550606528394506733009768543143165782073462205364184⟩ ⟨false, 0⟩ ⟨false,
  2896003173957028951615579703605088812318354624031905850287517054951992660658⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_305_1200 : bothSeg evalE (oGrid.idx 305) (oGrid.dm 305) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 305) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2896003173957028951615579703605088812318354624031905850287517054951992660658⟩ ⟨false, 0⟩ ⟨false,
  2888190017265419917816897673755310290997908053134575817305545112612169527944⟩ ⟨false,
  32132592094299825909776566160234864700529843019394033915721052154194273972⟩ = true := by
  decide +kernel

theorem b_305_1600 : bothSeg evalE (oGrid.idx 305) (oGrid.dm 305) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 305) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2888190017265419917816897673755310290997908053134575817305545112612169527944⟩ ⟨false,
  32132592094299825909776566160234864700529843019394033915721052154194273972⟩ ⟨false,
  2728695469713292988823151087072001398977318515789576746355867765683042306112⟩ ⟨false,
  191627139646426754903523152843543756721119380364393104865398399083321495804⟩ = true := by
  decide +kernel

theorem b_305_2000 : bothSeg evalE (oGrid.idx 305) (oGrid.dm 305) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 305) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2728695469713292988823151087072001398977318515789576746355867765683042306112⟩ ⟨false,
  191627139646426754903523152843543756721119380364393104865398399083321495804⟩ ⟨false,
  2720795748809539752644161187114425663769025512112950778816330901757258271828⟩ ⟨false,
  205218306634572228754811458808632807536240052980422014191565528118948581484⟩ = true := by
  decide +kernel

theorem b_305_2400 : bothLoop evalE (oGrid.idx 305) (oGrid.dm 305) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 305) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2720795748809539752644161187114425663769025512112950778816330901757258271828⟩ ⟨false,
  205218306634572228754811458808632807536240052980422014191565528118948581484⟩ = true := by
  decide +kernel

theorem o_row_305 : oGrid.row evalE 305 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_305_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_305_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_305_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_305_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_305_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_305_2000).1
    (bothLoop_sound b_305_2400).1))))))

theorem n_row_305 : nGrid.row evalE 305 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_305_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_305_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_305_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_305_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_305_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_305_2000).2 (bothLoop_sound b_305_2400).2))))))

theorem b_306_0 : bothSeg evalE (oGrid.idx 306) (oGrid.dm 306) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 306) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1588819366207088168171836063409313320750717761249747858524048804450936792356⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_306_400 : bothSeg evalE (oGrid.idx 306) (oGrid.dm 306) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 306) oGrid.kl oGrid.kr 400 400 ⟨false,
  1588819366207088168171836063409313320750717761249747858524048804450936792356⟩ ⟨false, 0⟩ ⟨false,
  2558063111689381200050713894401896848430199271728960115608903159801158767692⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_306_800 : bothSeg evalE (oGrid.idx 306) (oGrid.dm 306) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 306) oGrid.kl oGrid.kr 400 800 ⟨false,
  2558063111689381200050713894401896848430199271728960115608903159801158767692⟩ ⟨false, 0⟩ ⟨false,
  2882646417972640045793341931594531352039113598136984773501551003169258323560⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_306_1200 : bothSeg evalE (oGrid.idx 306) (oGrid.dm 306) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 306) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2882646417972640045793341931594531352039113598136984773501551003169258323560⟩ ⟨false, 0⟩ ⟨false,
  2874538884078179530905223033428362695003703711342885614846506689700798119612⟩ ⟨false,
  32101515725316479705563382721079686297172910008822857495036399970816240978⟩ = true := by
  decide +kernel

theorem b_306_1600 : bothSeg evalE (oGrid.idx 306) (oGrid.dm 306) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 306) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2874538884078179530905223033428362695003703711342885614846506689700798119612⟩ ⟨false,
  32101515725316479705563382721079686297172910008822857495036399970816240978⟩ ⟨false,
  2715050524287563226864097733873543707514451892551974082919314584977415869472⟩ ⟨false,
  191589875515932783746688682275898673786424728799734389422228504694198491118⟩ = true := by
  decide +kernel

theorem b_306_2000 : bothSeg evalE (oGrid.idx 306) (oGrid.dm 306) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 306) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2715050524287563226864097733873543707514451892551974082919314584977415869472⟩ ⟨false,
  191589875515932783746688682275898673786424728799734389422228504694198491118⟩ ⟨false,
  2707348114604866348517938822012828016906820886091720610692292218829960536928⟩ ⟨false,
  205043011270068907305766880034778568778309165505342652131211154574308758806⟩ = true := by
  decide +kernel

theorem b_306_2400 : bothLoop evalE (oGrid.idx 306) (oGrid.dm 306) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 306) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2707348114604866348517938822012828016906820886091720610692292218829960536928⟩ ⟨false,
  205043011270068907305766880034778568778309165505342652131211154574308758806⟩ = true := by
  decide +kernel

theorem o_row_306 : oGrid.row evalE 306 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_306_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_306_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_306_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_306_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_306_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_306_2000).1
    (bothLoop_sound b_306_2400).1))))))

theorem n_row_306 : nGrid.row evalE 306 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_306_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_306_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_306_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_306_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_306_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_306_2000).2 (bothLoop_sound b_306_2400).2))))))

theorem b_307_0 : bothSeg evalE (oGrid.idx 307) (oGrid.dm 307) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 307) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1581812831122083385060572038475414536692418596940937321650748839167892264574⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_307_400 : bothSeg evalE (oGrid.idx 307) (oGrid.dm 307) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 307) oGrid.kl oGrid.kr 400 400 ⟨false,
  1581812831122083385060572038475414536692418596940937321650748839167892264574⟩ ⟨false, 0⟩ ⟨false,
  2546598112557811127012670021710342860714179133454207139663146856212051517000⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_307_800 : bothSeg evalE (oGrid.idx 307) (oGrid.dm 307) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 307) oGrid.kl oGrid.kr 400 800 ⟨false,
  2546598112557811127012670021710342860714179133454207139663146856212051517000⟩ ⟨false, 0⟩ ⟨false,
  2869332111742089208482899450912312462714022710512210040919822780115235056576⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_307_1200 : bothSeg evalE (oGrid.idx 307) (oGrid.dm 307) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 307) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2869332111742089208482899450912312462714022710512210040919822780115235056576⟩ ⟨false, 0⟩ ⟨false,
  2860928252431830240109680869770400613129436455692976214094590905873848512046⟩ ⟨false,
  32074746621430844782554816209589540932415563027489588088615888645035694346⟩ = true := by
  decide +kernel

theorem b_307_1600 : bothSeg evalE (oGrid.idx 307) (oGrid.dm 307) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 307) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2860928252431830240109680869770400613129436455692976214094590905873848512046⟩ ⟨false,
  32074746621430844782554816209589540932415563027489588088615888645035694346⟩ ⟨false,
  2701451263712260371260538926964365349101244026115666903220542369708069949206⟩ ⟨false,
  191551735341000713631696759015624804960607992604798898962664424810814257186⟩ = true := by
  decide +kernel

theorem b_307_2000 : bothSeg evalE (oGrid.idx 307) (oGrid.dm 307) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 307) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2701451263712260371260538926964365349101244026115666903220542369708069949206⟩ ⟨false,
  191551735341000713631696759015624804960607992604798898962664424810814257186⟩ ⟨false,
  2693944233879277943052836877097758126530082449700370389101416059919695049774⟩ ⟨false,
  204867855971523350923691867090322551001184149981639430062642134748715808452⟩ = true := by
  decide +kernel

theorem b_307_2400 : bothLoop evalE (oGrid.idx 307) (oGrid.dm 307) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 307) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2693944233879277943052836877097758126530082449700370389101416059919695049774⟩ ⟨false,
  204867855971523350923691867090322551001184149981639430062642134748715808452⟩ = true := by
  decide +kernel

theorem o_row_307 : oGrid.row evalE 307 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_307_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_307_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_307_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_307_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_307_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_307_2000).1
    (bothLoop_sound b_307_2400).1))))))

theorem n_row_307 : nGrid.row evalE 307 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_307_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_307_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_307_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_307_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_307_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_307_2000).2 (bothLoop_sound b_307_2400).2))))))

theorem b_308_0 : bothSeg evalE (oGrid.idx 308) (oGrid.dm 308) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 308) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1574829156468650661533278010233689768157720685925797312797275742593271186844⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_308_400 : bothSeg evalE (oGrid.idx 308) (oGrid.dm 308) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 308) oGrid.kl oGrid.kr 400 400 ⟨false,
  1574829156468650661533278010233689768157720685925797312797275742593271186844⟩ ⟨false, 0⟩ ⟨false,
  2535169744174417540367055688804991874630100726872434676691533616115104398252⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_308_800 : bothSeg evalE (oGrid.idx 308) (oGrid.dm 308) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 308) oGrid.kl oGrid.kr 400 800 ⟨false,
  2535169744174417540367055688804991874630100726872434676691533616115104398252⟩ ⟨false, 0⟩ ⟨false,
  2856060078300251302093041787187860281986802520743247578729622405925874315308⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_308_1200 : bothSeg evalE (oGrid.idx 308) (oGrid.dm 308) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 308) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2856060078300251302093041787187860281986802520743247578729622405925874315308⟩ ⟨false, 0⟩ ⟨false,
  2847357538149132248068471205929021632598250043055140002187871517488281233758⟩ ⟨false,
  32052670401605801523237861889392128526925459678876616179474080696730445258⟩ = true := by
  decide +kernel

theorem b_308_1600 : bothSeg evalE (oGrid.idx 308) (oGrid.dm 308) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 308) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2847357538149132248068471205929021632598250043055140002187871517488281233758⟩ ⟨false,
  32052670401605801523237861889392128526925459678876616179474080696730445258⟩ ⟨false,
  2687897269192406268494895205779716356634629738991437431149367500332737833542⟩ ⟨false,
  191512939358331781096813862038697404490545763742579187217978097852273845474⟩ = true := by
  decide +kernel

theorem b_308_2000 : bothSeg evalE (oGrid.idx 308) (oGrid.dm 308) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 308) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2687897269192406268494895205779716356634629738991437431149367500332737833542⟩ ⟨false,
  191512939358331781096813862038697404490545763742579187217978097852273845474⟩ ⟨false,
  2680583630402613203660066981250710937266107293678221763515957989174111748410⟩ ⟨false,
  204692591602491416479552069005289690174765352844858912040083687162719575392⟩ = true := by
  decide +kernel

theorem b_308_2400 : bothLoop evalE (oGrid.idx 308) (oGrid.dm 308) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 308) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2680583630402613203660066981250710937266107293678221763515957989174111748410⟩ ⟨false,
  204692591602491416479552069005289690174765352844858912040083687162719575392⟩ = true := by
  decide +kernel

theorem o_row_308 : oGrid.row evalE 308 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_308_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_308_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_308_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_308_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_308_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_308_2000).1
    (bothLoop_sound b_308_2400).1))))))

theorem n_row_308 : nGrid.row evalE 308 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_308_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_308_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_308_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_308_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_308_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_308_2000).2 (bothLoop_sound b_308_2400).2))))))

theorem b_309_0 : bothSeg evalE (oGrid.idx 309) (oGrid.dm 309) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 309) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1567868286077524015251855976875908605355336380445701997727924119451014237882⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_309_400 : bothSeg evalE (oGrid.idx 309) (oGrid.dm 309) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 309) oGrid.kl oGrid.kr 400 400 ⟨false,
  1567868286077524015251855976875908605355336380445701997727924119451014237882⟩ ⟨false, 0⟩ ⟨false,
  2523777920690026657011869892866170122699114925815774092706403158033189002552⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_309_800 : bothSeg evalE (oGrid.idx 309) (oGrid.dm 309) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 309) oGrid.kl oGrid.kr 400 800 ⟨false,
  2523777920690026657011869892866170122699114925815774092706403158033189002552⟩ ⟨false, 0⟩ ⟨false,
  2842830249899840746977303267130322228767758149010430836858984853215665124462⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_309_1200 : bothSeg evalE (oGrid.idx 309) (oGrid.dm 309) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 309) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2842830249899840746977303267130322228767758149010430836858984853215665124462⟩ ⟨false, 0⟩ ⟨false,
  2833826455057674910028543868379696863223747914041222574031006943652281077212⟩ ⟨false,
  32035776229647647883519971989683158161011986883649337838360468228131533712⟩ = true := by
  decide +kernel

theorem b_309_1600 : bothSeg evalE (oGrid.idx 309) (oGrid.dm 309) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 309) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2833826455057674910028543868379696863223747914041222574031006943652281077212⟩ ⟨false,
  32035776229647647883519971989683158161011986883649337838360468228131533712⟩ ⟨false,
  2674388464120524015221264821030004862658189509595043298955956213764006334880⟩ ⟨false,
  191473767166798542690799019339375158726570391329828612913411198116406276044⟩ = true := by
  decide +kernel

theorem b_309_2000 : bothSeg evalE (oGrid.idx 309) (oGrid.dm 309) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 309) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2674388464120524015221264821030004862658189509595043298955956213764006334880⟩ ⟨false,
  191473767166798542690799019339375158726570391329828612913411198116406276044⟩ ⟨false,
  2667266182790484893222612022813163657458775477400204314683647186337127293822⟩ ⟨false,
  204518152576491194168533600796174896983201598417688854746909986610755943848⟩ = true := by
  decide +kernel

theorem b_309_2400 : bothLoop evalE (oGrid.idx 309) (oGrid.dm 309) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 309) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2667266182790484893222612022813163657458775477400204314683647186337127293822⟩ ⟨false,
  204518152576491194168533600796174896983201598417688854746909986610755943848⟩ = true := by
  decide +kernel

theorem o_row_309 : oGrid.row evalE 309 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_309_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_309_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_309_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_309_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_309_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_309_2000).1
    (bothLoop_sound b_309_2400).1))))))

theorem n_row_309 : nGrid.row evalE 309 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_309_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_309_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_309_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_309_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_309_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_309_2000).2 (bothLoop_sound b_309_2400).2))))))

theorem b_310_0 : bothSeg evalE (oGrid.idx 310) (oGrid.dm 310) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 310) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1560930165271783578759352991952543883984164615670084741701628728951964119876⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_310_400 : bothSeg evalE (oGrid.idx 310) (oGrid.dm 310) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 310) oGrid.kl oGrid.kr 400 400 ⟨false,
  1560930165271783578759352991952543883984164615670084741701628728951964119876⟩ ⟨false, 0⟩ ⟨false,
  2512422560220709697772122791440065996759061621252344459550285890864952710962⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_310_800 : bothSeg evalE (oGrid.idx 310) (oGrid.dm 310) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 310) oGrid.kl oGrid.kr 400 800 ⟨false,
  2512422560220709697772122791440065996759061621252344459550285890864952710962⟩ ⟨false, 0⟩ ⟨false,
  2829642565689834649701606627991853461234594981521489167178662917384498099960⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_310_1200 : bothSeg evalE (oGrid.idx 310) (oGrid.dm 310) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 310) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2829642565689834649701606627991853461234594981521489167178662917384498099960⟩ ⟨false, 0⟩ ⟨false,
  2820334720088593269636844249081177610758625173366226242396871347030368516146⟩ ⟨false,
  32024010680896840151074191267889498986900330637410509264918785517014068330⟩ = true := by
  decide +kernel

theorem b_310_1600 : bothSeg evalE (oGrid.idx 310) (oGrid.dm 310) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 310) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2820334720088593269636844249081177610758625173366226242396871347030368516146⟩ ⟨false,
  32024010680896840151074191267889498986900330637410509264918785517014068330⟩ ⟨false,
  2660924763313635702002097626444879785222544976543254433532106123582180881700⟩ ⟨false,
  191433967455854407785820813904187324522980527460382318129684008965201702776⟩ = true := by
  decide +kernel

theorem b_310_2000 : bothSeg evalE (oGrid.idx 310) (oGrid.dm 310) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 310) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2660924763313635702002097626444879785222544976543254433532106123582180881700⟩ ⟨false,
  191433967455854407785820813904187324522980527460382318129684008965201702776⟩ ⟨false,
  2653991795506793743175477000342190903675708925203804330493754024425432409232⟩ ⟨false,
  204344036433529831751186232459229860722435457233779690922556895886129887216⟩ = true := by
  decide +kernel

theorem b_310_2400 : bothLoop evalE (oGrid.idx 310) (oGrid.dm 310) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 310) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2653991795506793743175477000342190903675708925203804330493754024425432409232⟩ ⟨false,
  204344036433529831751186232459229860722435457233779690922556895886129887216⟩ = true := by
  decide +kernel

theorem o_row_310 : oGrid.row evalE 310 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_310_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_310_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_310_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_310_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_310_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_310_2000).1
    (bothLoop_sound b_310_2400).1))))))

theorem n_row_310 : nGrid.row evalE 310 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_310_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_310_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_310_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_310_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_310_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_310_2000).2 (bothLoop_sound b_310_2400).2))))))

theorem b_311_0 : bothSeg evalE (oGrid.idx 311) (oGrid.dm 311) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 311) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1554014726299092325002461945537474195325506730403482704630364565273425422396⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_311_400 : bothSeg evalE (oGrid.idx 311) (oGrid.dm 311) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 311) oGrid.kl oGrid.kr 400 400 ⟨false,
  1554014726299092325002461945537474195325506730403482704630364565273425422396⟩ ⟨false, 0⟩ ⟨false,
  2501103570585736046872236733543980256715302663530209632412637783361198055976⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_311_800 : bothSeg evalE (oGrid.idx 311) (oGrid.dm 311) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 311) oGrid.kl oGrid.kr 400 800 ⟨false,
  2501103570585736046872236733543980256715302663530209632412637783361198055976⟩ ⟨false, 0⟩ ⟨false,
  2816496902378727896781730294770951567602214216118757427390316692623282840842⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_311_1200 : bothSeg evalE (oGrid.idx 311) (oGrid.dm 311) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 311) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2816496902378727896781730294770951567602214216118757427390316692623282840842⟩ ⟨false, 0⟩ ⟨false,
  2806882232423128861993391958543809599382011873115166365111442429268215180272⟩ ⟨false,
  32017401766900558105373481127723170833033530800469088554354400402240859900⟩ = true := by
  decide +kernel

theorem b_311_1600 : bothSeg evalE (oGrid.idx 311) (oGrid.dm 311) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 311) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2806882232423128861993391958543809599382011873115166365111442429268215180272⟩ ⟨false,
  32017401766900558105373481127723170833033530800469088554354400402240859900⟩ ⟨false,
  2647506175886710246214026702321319615373112094192565286953980580176750434132⟩ ⟨false,
  191393458303319173884738737350213154841933309723070166711816249493705606040⟩ = true := by
  decide +kernel

theorem b_311_2000 : bothSeg evalE (oGrid.idx 311) (oGrid.dm 311) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 311) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2647506175886710246214026702321319615373112094192565286953980580176750434132⟩ ⟨false,
  191393458303319173884738737350213154841933309723070166711816249493705606040⟩ ⟨false,
  2640760448600228245684992221177563339252697728270579839589078110850167912806⟩ ⟨false,
  204169837502594830521486276478149742620107421859428356945708105178774308218⟩ = true := by
  decide +kernel

theorem b_311_2400 : bothLoop evalE (oGrid.idx 311) (oGrid.dm 311) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 311) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2640760448600228245684992221177563339252697728270579839589078110850167912806⟩ ⟨false,
  204169837502594830521486276478149742620107421859428356945708105178774308218⟩ = true := by
  decide +kernel

theorem o_row_311 : oGrid.row evalE 311 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_311_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_311_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_311_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_311_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_311_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_311_2000).1
    (bothLoop_sound b_311_2400).1))))))

theorem n_row_311 : nGrid.row evalE 311 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_311_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_311_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_311_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_311_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_311_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_311_2000).2 (bothLoop_sound b_311_2400).2))))))

end SandierSerfaty.CertData.Box

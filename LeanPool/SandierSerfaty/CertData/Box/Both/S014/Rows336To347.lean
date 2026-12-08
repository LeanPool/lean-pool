/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 336–347

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_336_0 : bothSeg evalE (oGrid.idx 336) (oGrid.dm 336) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 336) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1388332138751268653894100066241930850047156656980718160314133575154286498180⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_336_400 : bothSeg evalE (oGrid.idx 336) (oGrid.dm 336) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 336) oGrid.kl oGrid.kr 400 400 ⟨false,
  1388332138751268653894100066241930850047156656980718160314133575154286498180⟩ ⟨false, 0⟩ ⟨false,
  2229700932433438080481168300058005237087446120703284023302505703542794512198⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_336_800 : bothSeg evalE (oGrid.idx 336) (oGrid.dm 336) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 336) oGrid.kl oGrid.kr 400 800 ⟨false,
  2229700932433438080481168300058005237087446120703284023302505703542794512198⟩ ⟨false, 0⟩ ⟨false,
  2501244079120458416689226086257172635858681134625756890992966767301318613390⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_336_1200 : bothSeg evalE (oGrid.idx 336) (oGrid.dm 336) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 336) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2501244079120458416689226086257172635858681134625756890992966767301318613390⟩ ⟨false, 0⟩ ⟨false,
  2482631998753961540081343254832220989474423337448986565830088617712273054062⟩ ⟨false,
  33942861559550100832676002824295365491358773198166712813979342491844082590⟩ = true := by
  decide +kernel

theorem b_336_1600 : bothSeg evalE (oGrid.idx 336) (oGrid.dm 336) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 336) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2482631998753961540081343254832220989474423337448986565830088617712273054062⟩ ⟨false,
  33942861559550100832676002824295365491358773198166712813979342491844082590⟩ ⟨false,
  2326392082671640259150429227247390689882466100127180236143495177630082242234⟩ ⟨false,
  190182777641871381763590030409125665083316010519973042500572782574034894418⟩ = true := by
  decide +kernel

theorem b_336_2000 : bothSeg evalE (oGrid.idx 336) (oGrid.dm 336) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 336) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2326392082671640259150429227247390689882466100127180236143495177630082242234⟩ ⟨false,
  190182777641871381763590030409125665083316010519973042500572782574034894418⟩ ⟨false,
  2323575718927936126465672125938614712530050221459243102771167292033967392698⟩ ⟨false,
  199892434084122451500413680358056285602051149784662107449001252521895684234⟩ = true := by
  decide +kernel

theorem b_336_2400 : bothLoop evalE (oGrid.idx 336) (oGrid.dm 336) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 336) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2323575718927936126465672125938614712530050221459243102771167292033967392698⟩ ⟨false,
  199892434084122451500413680358056285602051149784662107449001252521895684234⟩ = true := by
  decide +kernel

theorem o_row_336 : oGrid.row evalE 336 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_336_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_336_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_336_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_336_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_336_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_336_2000).1
    (bothLoop_sound b_336_2400).1))))))

theorem n_row_336 : nGrid.row evalE 336 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_336_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_336_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_336_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_336_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_336_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_336_2000).2 (bothLoop_sound b_336_2400).2))))))

theorem b_337_0 : bothSeg evalE (oGrid.idx 337) (oGrid.dm 337) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 337) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1381986278592089573867193370186965688930416773567326488851267875031878711182⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_337_400 : bothSeg evalE (oGrid.idx 337) (oGrid.dm 337) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 337) oGrid.kl oGrid.kr 400 400 ⟨false,
  1381986278592089573867193370186965688930416773567326488851267875031878711182⟩ ⟨false, 0⟩ ⟨false,
  2219297847291286186524247709616772705906620584306591026617386600648112843110⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_337_800 : bothSeg evalE (oGrid.idx 337) (oGrid.dm 337) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 337) oGrid.kl oGrid.kr 400 800 ⟨false,
  2219297847291286186524247709616772705906620584306591026617386600648112843110⟩ ⟨false, 0⟩ ⟨false,
  2489158824980971905777604006941199950687266897951881499171647621908795521162⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_337_1200 : bothSeg evalE (oGrid.idx 337) (oGrid.dm 337) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 337) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2489158824980971905777604006941199950687266897951881499171647621908795521162⟩ ⟨false, 0⟩ ⟨false,
  2470122281914231931485478531553245851089376107471805143431815383528769853936⟩ ⟨false,
  34114647669842244735830420751525459015198360554066860682517891730204386910⟩ = true := by
  decide +kernel

theorem b_337_1600 : bothSeg evalE (oGrid.idx 337) (oGrid.dm 337) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 337) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2470122281914231931485478531553245851089376107471805143431815383528769853936⟩ ⟨false,
  34114647669842244735830420751525459015198360554066860682517891730204386910⟩ ⟨false,
  2314110470852293497880030457056948646296112231645623116648595144030616678100⟩ ⟨false,
  190126458731780678341278495247822663808462236380248887465738131228357562746⟩ = true := by
  decide +kernel

theorem b_337_2000 : bothSeg evalE (oGrid.idx 337) (oGrid.dm 337) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 337) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2314110470852293497880030457056948646296112231645623116648595144030616678100⟩ ⟨false,
  190126458731780678341278495247822663808462236380248887465738131228357562746⟩ ⟨false,
  2311419129078485621081666359475719814467683201468829516976783249248914047400⟩ ⟨false,
  199725212570010983949898849606003715085375196772919477033658738645839946762⟩ = true := by
  decide +kernel

theorem b_337_2400 : bothLoop evalE (oGrid.idx 337) (oGrid.dm 337) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 337) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2311419129078485621081666359475719814467683201468829516976783249248914047400⟩ ⟨false,
  199725212570010983949898849606003715085375196772919477033658738645839946762⟩ = true := by
  decide +kernel

theorem o_row_337 : oGrid.row evalE 337 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_337_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_337_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_337_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_337_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_337_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_337_2000).1
    (bothLoop_sound b_337_2400).1))))))

theorem n_row_337 : nGrid.row evalE 337 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_337_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_337_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_337_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_337_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_337_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_337_2000).2 (bothLoop_sound b_337_2400).2))))))

theorem b_338_0 : bothSeg evalE (oGrid.idx 338) (oGrid.dm 338) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 338) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1375661557359605446218948311264757820711751253657753266395073789108566074526⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_338_400 : bothSeg evalE (oGrid.idx 338) (oGrid.dm 338) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 338) oGrid.kl oGrid.kr 400 400 ⟨false,
  1375661557359605446218948311264757820711751253657753266395073789108566074526⟩ ⟨false, 0⟩ ⟨false,
  2208928862582808646821172727409645695044922745334494892878506174400768273090⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_338_800 : bothSeg evalE (oGrid.idx 338) (oGrid.dm 338) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 338) oGrid.kl oGrid.kr 400 800 ⟨false,
  2208928862582808646821172727409645695044922745334494892878506174400768273090⟩ ⟨false, 0⟩ ⟨false,
  2477113146750120062602752114174769684188856440595496306220545004065820842190⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_338_1200 : bothSeg evalE (oGrid.idx 338) (oGrid.dm 338) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 338) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2477113146750120062602752114174769684188856440595496306220545004065820842190⟩ ⟨false, 0⟩ ⟨false,
  2457647006911803377792961456684921965023380705940952878045076826223407850430⟩ ⟨false,
  34294549749441426385438309570419459088780332953534052191858344261639503020⟩ = true := by
  decide +kernel

theorem b_338_1600 : bothSeg evalE (oGrid.idx 338) (oGrid.dm 338) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 338) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2457647006911803377792961456684921965023380705940952878045076826223407850430⟩ ⟨false,
  34294549749441426385438309570419459088780332953534052191858344261639503020⟩ ⟨false,
  2301871727741495082770721650222506037038432826469130511885413009324700451702⟩ ⟨false,
  190069828919749721407678116032835387073728212425356418351522161160346901748⟩ = true := by
  decide +kernel

theorem b_338_2000 : bothSeg evalE (oGrid.idx 338) (oGrid.dm 338) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 338) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2301871727741495082770721650222506037038432826469130511885413009324700451702⟩ ⟨false,
  190069828919749721407678116032835387073728212425356418351522161160346901748⟩ ⟨false,
  2299302815279623635594635985362720053144283146638391744753871872788569043900⟩ ⟨false,
  199559861984936950148385732484707625516744789373727311687043942903033333282⟩ = true := by
  decide +kernel

theorem b_338_2400 : bothLoop evalE (oGrid.idx 338) (oGrid.dm 338) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 338) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2299302815279623635594635985362720053144283146638391744753871872788569043900⟩ ⟨false,
  199559861984936950148385732484707625516744789373727311687043942903033333282⟩ = true := by
  decide +kernel

theorem o_row_338 : oGrid.row evalE 338 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_338_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_338_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_338_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_338_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_338_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_338_2000).1
    (bothLoop_sound b_338_2400).1))))))

theorem n_row_338 : nGrid.row evalE 338 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_338_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_338_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_338_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_338_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_338_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_338_2000).2 (bothLoop_sound b_338_2400).2))))))

theorem b_339_0 : bothSeg evalE (oGrid.idx 339) (oGrid.dm 339) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 339) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1369357928207058722170133724256042128013478280997030005477086500673261114752⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_339_400 : bothSeg evalE (oGrid.idx 339) (oGrid.dm 339) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 339) oGrid.kl oGrid.kr 400 400 ⟨false,
  1369357928207058722170133724256042128013478280997030005477086500673261114752⟩ ⟨false, 0⟩ ⟨false,
  2198593894132793719141371313474561714664855807168047869298609870010136419698⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_339_800 : bothSeg evalE (oGrid.idx 339) (oGrid.dm 339) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 339) oGrid.kl oGrid.kr 400 800 ⟨false,
  2198593894132793719141371313474561714664855807168047869298609870010136419698⟩ ⟨false, 0⟩ ⟨false,
  2465106930687303476712320989414590266278898337826208293070603317437136000040⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_339_1200 : bothSeg evalE (oGrid.idx 339) (oGrid.dm 339) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 339) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2465106930687303476712320989414590266278898337826208293070603317437136000040⟩ ⟨false, 0⟩ ⟨false,
  2445204791767181657324681679326937360871115550181216165815316463122069345384⟩ ⟨false,
  34482689658524010433101608954738790853863648544853751586988935364422222512⟩ = true := by
  decide +kernel

theorem b_339_1600 : bothSeg evalE (oGrid.idx 339) (oGrid.dm 339) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 339) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2445204791767181657324681679326937360871115550181216165815316463122069345384⟩ ⟨false,
  34482689658524010433101608954738790853863648544853751586988935364422222512⟩ ⟨false,
  2289674460406341492426143200964750264765701889722947102235729298077529740432⟩ ⟨false,
  190013021019364175331640087316925886959277309003122815166576100408961827464⟩ = true := by
  decide +kernel

theorem b_339_2000 : bothSeg evalE (oGrid.idx 339) (oGrid.dm 339) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 339) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2289674460406341492426143200964750264765701889722947102235729298077529740432⟩ ⟨false,
  190013021019364175331640087316925886959277309003122815166576100408961827464⟩ ⟨false,
  2287225428072752873565155722005569327659625844189554706843040520739125896906⟩ ⟨false,
  199398128346219222886094482152447350755275585804031839028977247480228196742⟩ = true := by
  decide +kernel

theorem b_339_2400 : bothLoop evalE (oGrid.idx 339) (oGrid.dm 339) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 339) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2287225428072752873565155722005569327659625844189554706843040520739125896906⟩ ⟨false,
  199398128346219222886094482152447350755275585804031839028977247480228196742⟩ = true := by
  decide +kernel

theorem o_row_339 : oGrid.row evalE 339 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_339_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_339_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_339_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_339_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_339_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_339_2000).1
    (bothLoop_sound b_339_2400).1))))))

theorem n_row_339 : nGrid.row evalE 339 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_339_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_339_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_339_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_339_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_339_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_339_2000).2 (bothLoop_sound b_339_2400).2))))))

theorem b_340_0 : bothSeg evalE (oGrid.idx 340) (oGrid.dm 340) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 340) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1363075330118131246284020536594054233738201958023796415651033996048435523262⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_340_400 : bothSeg evalE (oGrid.idx 340) (oGrid.dm 340) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 340) oGrid.kl oGrid.kr 400 400 ⟨false,
  1363075330118131246284020536594054233738201958023796415651033996048435523262⟩ ⟨false, 0⟩ ⟨false,
  2188292863681535309972422399550055817961565051379159019587024159908629405658⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_340_800 : bothSeg evalE (oGrid.idx 340) (oGrid.dm 340) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 340) oGrid.kl oGrid.kr 400 800 ⟨false,
  2188292863681535309972422399550055817961565051379159019587024159908629405658⟩ ⟨false, 0⟩ ⟨false,
  2453140076327915520667051043860674168134561307413270463676520677096324643284⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_340_1200 : bothSeg evalE (oGrid.idx 340) (oGrid.dm 340) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 340) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2453140076327915520667051043860674168134561307413270463676520677096324643284⟩ ⟨false, 0⟩ ⟨false,
  2432796436555447123232004068049839782486300291902229379419062875951228991328⟩ ⟨false,
  34678548143392019891302026788549739463335287639815921611470527805405426332⟩ = true := by
  decide +kernel

theorem b_340_1600 : bothSeg evalE (oGrid.idx 340) (oGrid.dm 340) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 340) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2432796436555447123232004068049839782486300291902229379419062875951228991328⟩ ⟨false,
  34678548143392019891302026788549739463335287639815921611470527805405426332⟩ ⟨false,
  2277519471387235044378201906656746258042402960872621991943891506210447728746⟩ ⟨false,
  189955513311604098745104188181643263907232618669423309086641897546186688914⟩ = true := by
  decide +kernel

theorem b_340_2000 : bothSeg evalE (oGrid.idx 340) (oGrid.dm 340) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 340) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2277519471387235044378201906656746258042402960872621991943891506210447728746⟩ ⟨false,
  189955513311604098745104188181643263907232618669423309086641897546186688914⟩ ⟨false,
  2275187771394980117330103494469763907508830609037856671983628731386477694966⟩ ⟨false,
  199237591211740817843187158825078329274739980568994497722546311433200524130⟩ = true := by
  decide +kernel

theorem b_340_2400 : bothLoop evalE (oGrid.idx 340) (oGrid.dm 340) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 340) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2275187771394980117330103494469763907508830609037856671983628731386477694966⟩ ⟨false,
  199237591211740817843187158825078329274739980568994497722546311433200524130⟩ = true := by
  decide +kernel

theorem o_row_340 : oGrid.row evalE 340 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_340_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_340_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_340_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_340_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_340_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_340_2000).1
    (bothLoop_sound b_340_2400).1))))))

theorem n_row_340 : nGrid.row evalE 340 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_340_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_340_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_340_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_340_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_340_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_340_2000).2 (bothLoop_sound b_340_2400).2))))))

theorem b_341_0 : bothSeg evalE (oGrid.idx 341) (oGrid.dm 341) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 341) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1356813717753428595237907592896713084963384612855093478618567994627944823210⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_341_400 : bothSeg evalE (oGrid.idx 341) (oGrid.dm 341) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 341) oGrid.kl oGrid.kr 400 400 ⟨false,
  1356813717753428595237907592896713084963384612855093478618567994627944823210⟩ ⟨false, 0⟩ ⟨false,
  2178025697721352077065746436056872429255737821594938393696940003015875683640⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_341_800 : bothSeg evalE (oGrid.idx 341) (oGrid.dm 341) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 341) oGrid.kl oGrid.kr 400 800 ⟨false,
  2178025697721352077065746436056872429255737821594938393696940003015875683640⟩ ⟨false, 0⟩ ⟨false,
  2441212567965246318974297660534889543394256467362725402369389032835918853074⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_341_1200 : bothSeg evalE (oGrid.idx 341) (oGrid.dm 341) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 341) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2441212567965246318974297660534889543394256467362725402369389032835918853074⟩ ⟨false, 0⟩ ⟨false,
  2420421879767426727453803933954686194610478968948797318245676851668177700104⟩ ⟨false,
  34882138083670457371580189862084025143831000818638813951645886117798719308⟩ = true := by
  decide +kernel

theorem b_341_1600 : bothSeg evalE (oGrid.idx 341) (oGrid.dm 341) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 341) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2420421879767426727453803933954686194610478968948797318245676851668177700104⟩ ⟨false,
  34882138083670457371580189862084025143831000818638813951645886117798719308⟩ ⟨false,
  2265406736309596880639953640690390106912838595648459572425978740654221902330⟩ ⟨false,
  189897281541500304185430483126380112841471374118976559771343997131754517082⟩ = true := by
  decide +kernel

theorem b_341_2000 : bothSeg evalE (oGrid.idx 341) (oGrid.dm 341) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 341) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2265406736309596880639953640690390106912838595648459572425978740654221902330⟩ ⟨false,
  189897281541500304185430483126380112841471374118976559771343997131754517082⟩ ⟨false,
  2263189822360374875137734242891340958392763373327542811816726715507624721420⟩ ⟨false,
  199078807565394909974111778353580986841830572422124206841250638152378645814⟩ = true := by
  decide +kernel

theorem b_341_2400 : bothLoop evalE (oGrid.idx 341) (oGrid.dm 341) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 341) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2263189822360374875137734242891340958392763373327542811816726715507624721420⟩ ⟨false,
  199078807565394909974111778353580986841830572422124206841250638152378645814⟩ = true := by
  decide +kernel

theorem o_row_341 : oGrid.row evalE 341 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_341_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_341_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_341_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_341_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_341_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_341_2000).1
    (bothLoop_sound b_341_2400).1))))))

theorem n_row_341 : nGrid.row evalE 341 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_341_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_341_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_341_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_341_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_341_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_341_2000).2 (bothLoop_sound b_341_2400).2))))))

theorem b_342_0 : bothSeg evalE (oGrid.idx 342) (oGrid.dm 342) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 342) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1350573021244105014789888819477675373102778015570354651437196205570322069414⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_342_400 : bothSeg evalE (oGrid.idx 342) (oGrid.dm 342) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 342) oGrid.kl oGrid.kr 400 400 ⟨false,
  1350573021244105014789888819477675373102778015570354651437196205570322069414⟩ ⟨false, 0⟩ ⟨false,
  2167792297933364803289696473485779931674733515831901778753741775233254879394⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_342_800 : bothSeg evalE (oGrid.idx 342) (oGrid.dm 342) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 342) oGrid.kl oGrid.kr 400 800 ⟨false,
  2167792297933364803289696473485779931674733515831901778753741775233254879394⟩ ⟨false, 0⟩ ⟨false,
  2429324251848865686087988407786098861515195520528454148982135362901255054094⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_342_1200 : bothSeg evalE (oGrid.idx 342) (oGrid.dm 342) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 342) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2429324251848865686087988407786098861515195520528454148982135362901255054094⟩ ⟨false, 0⟩ ⟨false,
  2408080991433965969423864509357214643045512702413201626066937108850628527924⟩ ⟨false,
  35093437256269060612111920067147156616655373840656794612621162875537575402⟩ = true := by
  decide +kernel

theorem b_342_1600 : bothSeg evalE (oGrid.idx 342) (oGrid.dm 342) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 342) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2408080991433965969423864509357214643045512702413201626066937108850628527924⟩ ⟨false,
  35093437256269060612111920067147156616655373840656794612621162875537575402⟩ ⟨false,
  2253336096597799289335597227586688508101160022324934542969509730607765181638⟩ ⟨false,
  189838332092435740700379201837673291561008053928923877710048541118400921688⟩ = true := by
  decide +kernel

theorem b_342_2000 : bothSeg evalE (oGrid.idx 342) (oGrid.dm 342) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 342) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2253336096597799289335597227586688508101160022324934542969509730607765181638⟩ ⟨false,
  189838332092435740700379201837673291561008053928923877710048541118400921688⟩ ⟨false,
  2251231404440245255529430024410549055681204778294618439990546264651052262470⟩ ⟨false,
  198922301205181751196359077232790184960028343259711554861470953059735384078⟩ = true := by
  decide +kernel

theorem b_342_2400 : bothLoop evalE (oGrid.idx 342) (oGrid.dm 342) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 342) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2251231404440245255529430024410549055681204778294618439990546264651052262470⟩ ⟨false,
  198922301205181751196359077232790184960028343259711554861470953059735384078⟩ = true := by
  decide +kernel

theorem o_row_342 : oGrid.row evalE 342 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_342_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_342_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_342_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_342_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_342_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_342_2000).1
    (bothLoop_sound b_342_2400).1))))))

theorem n_row_342 : nGrid.row evalE 342 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_342_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_342_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_342_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_342_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_342_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_342_2000).2 (bothLoop_sound b_342_2400).2))))))

theorem b_343_0 : bothSeg evalE (oGrid.idx 343) (oGrid.dm 343) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 343) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1344353195625195131026359464933551111669171718313754131995373579737974474042⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_343_400 : bothSeg evalE (oGrid.idx 343) (oGrid.dm 343) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 343) oGrid.kl oGrid.kr 400 400 ⟨false,
  1344353195625195131026359464933551111669171718313754131995373579737974474042⟩ ⟨false, 0⟩ ⟨false,
  2157592589069134778645006175155093332098905563504051328848637373230786594804⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_343_800 : bothSeg evalE (oGrid.idx 343) (oGrid.dm 343) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 343) oGrid.kl oGrid.kr 400 800 ⟨false,
  2157592589069134778645006175155093332098905563504051328848637373230786594804⟩ ⟨false, 0⟩ ⟨false,
  2417475019593110048977012118342804150224953474011726732769549251115998688266⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_343_1200 : bothSeg evalE (oGrid.idx 343) (oGrid.dm 343) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 343) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2417475019593110048977012118342804150224953474011726732769549251115998688266⟩ ⟨false, 0⟩ ⟨false,
  2395773747250108089277964914098549912953296580686047364846859525791382371042⟩ ⟨false,
  35312894430115980660158351637962555476015184352068360950237654391113040386⟩ = true := by
  decide +kernel

theorem b_343_1600 : bothSeg evalE (oGrid.idx 343) (oGrid.dm 343) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 343) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2395773747250108089277964914098549912953296580686047364846859525791382371042⟩ ⟨false,
  35312894430115980660158351637962555476015184352068360950237654391113040386⟩ ⟨false,
  2241307514797676033927561626517599597141687717421200242272012603029741441212⟩ ⟨false,
  189779126882548036010561639218912871287624047616915483525084577152753970216⟩ = true := by
  decide +kernel

theorem b_343_2000 : bothSeg evalE (oGrid.idx 343) (oGrid.dm 343) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 343) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2241307514797676033927561626517599597141687717421200242272012603029741441212⟩ ⟨false,
  189779126882548036010561639218912871287624047616915483525084577152753970216⟩ ⟨false,
  2239312498922126620057740367770822068644804737245006821347710064550401813048⟩ ⟨false,
  198767450808179378587502816849958157765558973571618675510877550090237522816⟩ = true := by
  decide +kernel

theorem b_343_2400 : bothLoop evalE (oGrid.idx 343) (oGrid.dm 343) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 343) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2239312498922126620057740367770822068644804737245006821347710064550401813048⟩ ⟨false,
  198767450808179378587502816849958157765558973571618675510877550090237522816⟩ = true := by
  decide +kernel

theorem o_row_343 : oGrid.row evalE 343 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_343_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_343_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_343_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_343_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_343_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_343_2000).1
    (bothLoop_sound b_343_2400).1))))))

theorem n_row_343 : nGrid.row evalE 343 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_343_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_343_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_343_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_343_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_343_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_343_2000).2 (bothLoop_sound b_343_2400).2))))))

theorem b_344_0 : bothSeg evalE (oGrid.idx 344) (oGrid.dm 344) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 344) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1338154187386331394852115721397552362464555661257198391026153275801200317220⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_344_400 : bothSeg evalE (oGrid.idx 344) (oGrid.dm 344) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 344) oGrid.kl oGrid.kr 400 400 ⟨false,
  1338154187386331394852115721397552362464555661257198391026153275801200317220⟩ ⟨false, 0⟩ ⟨false,
  2147426494372836034498969874782161603902679056041074283498406758859377336656⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_344_800 : bothSeg evalE (oGrid.idx 344) (oGrid.dm 344) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 344) oGrid.kl oGrid.kr 400 800 ⟨false,
  2147426494372836034498969874782161603902679056041074283498406758859377336656⟩ ⟨false, 0⟩ ⟨false,
  2405664841740212975838471305838919336092694587250847220889014606806185937154⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_344_1200 : bothSeg evalE (oGrid.idx 344) (oGrid.dm 344) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 344) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2405664841740212975838471305838919336092694587250847220889014606806185937154⟩ ⟨false, 0⟩ ⟨false,
  2383499976286729389468651708901440359966404820383677450492989477824037158394⟩ ⟨false,
  35540138053456091641507535547307614914278127947487976085801022560054999708⟩ = true := by
  decide +kernel

theorem b_344_1600 : bothSeg evalE (oGrid.idx 344) (oGrid.dm 344) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 344) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2383499976286729389468651708901440359966404820383677450492989477824037158394⟩ ⟨false,
  35540138053456091641507535547307614914278127947487976085801022560054999708⟩ ⟨false,
  2229320868029052225851453948875606841682027447964152918927015525018139157256⟩ ⟨false,
  189719246311133255258705295573141133198655500367012507651774975365953000846⟩ = true := by
  decide +kernel

theorem b_344_2000 : bothSeg evalE (oGrid.idx 344) (oGrid.dm 344) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 344) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2229320868029052225851453948875606841682027447964152918927015525018139157256⟩ ⟨false,
  189719246311133255258705295573141133198655500367012507651774975365953000846⟩ ⟨false,
  2227433001174917217561063371098336385683823715796908210503257738331096877882⟩ ⟨false,
  198615139882341013498391041426567292400379693200668285656449466653830625620⟩ = true := by
  decide +kernel

theorem b_344_2400 : bothLoop evalE (oGrid.idx 344) (oGrid.dm 344) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 344) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2227433001174917217561063371098336385683823715796908210503257738331096877882⟩ ⟨false,
  198615139882341013498391041426567292400379693200668285656449466653830625620⟩ = true := by
  decide +kernel

theorem o_row_344 : oGrid.row evalE 344 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_344_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_344_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_344_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_344_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_344_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_344_2000).1
    (bothLoop_sound b_344_2400).1))))))

theorem n_row_344 : nGrid.row evalE 344 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_344_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_344_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_344_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_344_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_344_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_344_2000).2 (bothLoop_sound b_344_2400).2))))))

theorem b_345_0 : bothSeg evalE (oGrid.idx 345) (oGrid.dm 345) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 345) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1331975937551779578201487009422269286622395682519087549772946075634514138544⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_345_400 : bothSeg evalE (oGrid.idx 345) (oGrid.dm 345) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 345) oGrid.kl oGrid.kr 400 400 ⟨false,
  1331975937551779578201487009422269286622395682519087549772946075634514138544⟩ ⟨false, 0⟩ ⟨false,
  2137293932421747919800198548942655399465261959577847252990223935552943493604⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_345_800 : bothSeg evalE (oGrid.idx 345) (oGrid.dm 345) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 345) oGrid.kl oGrid.kr 400 800 ⟨false,
  2137293932421747919800198548942655399465261959577847252990223935552943493604⟩ ⟨false, 0⟩ ⟨false,
  2393893633793412571695104441955798749123734005273334734704116386049989098018⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_345_1200 : bothSeg evalE (oGrid.idx 345) (oGrid.dm 345) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 345) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2393893633793412571695104441955798749123734005273334734704116386049989098018⟩ ⟨false, 0⟩ ⟨false,
  2371259757375508295061981817363606820827000839703638943962643871777229712744⟩ ⟨false,
  35774993103339335247850179460125706128635155701311743585575514222617715710⟩ = true := by
  decide +kernel

theorem b_345_1600 : bothSeg evalE (oGrid.idx 345) (oGrid.dm 345) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 345) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2371259757375508295061981817363606820827000839703638943962643871777229712744⟩ ⟨false,
  35774993103339335247850179460125706128635155701311743585575514222617715710⟩ ⟨false,
  2217376153559506356530350720017826696338198333617598886303885164857305586356⟩ ⟨false,
  189658596919341273779481276805905830617437661787351801244334221142541842098⟩ = true := by
  decide +kernel

theorem b_345_2000 : bothSeg evalE (oGrid.idx 345) (oGrid.dm 345) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 345) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2217376153559506356530350720017826696338198333617598886303885164857305586356⟩ ⟨false,
  189658596919341273779481276805905830617437661787351801244334221142541842098⟩ ⟨false,
  2215592905967930834917122270147970796870554681786768400967158428016419467938⟩ ⟨false,
  198464738524719431328174727227926040268089417278033347565287326282419498900⟩ = true := by
  decide +kernel

theorem b_345_2400 : bothLoop evalE (oGrid.idx 345) (oGrid.dm 345) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 345) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2215592905967930834917122270147970796870554681786768400967158428016419467938⟩ ⟨false,
  198464738524719431328174727227926040268089417278033347565287326282419498900⟩ = true := by
  decide +kernel

theorem o_row_345 : oGrid.row evalE 345 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_345_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_345_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_345_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_345_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_345_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_345_2000).1
    (bothLoop_sound b_345_2400).1))))))

theorem n_row_345 : nGrid.row evalE 345 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_345_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_345_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_345_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_345_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_345_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_345_2000).2 (bothLoop_sound b_345_2400).2))))))

theorem b_346_0 : bothSeg evalE (oGrid.idx 346) (oGrid.dm 346) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 346) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1325818398650530970000407251635505232836541609737932894607011940184309017780⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_346_400 : bothSeg evalE (oGrid.idx 346) (oGrid.dm 346) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 346) oGrid.kl oGrid.kr 400 400 ⟨false,
  1325818398650530970000407251635505232836541609737932894607011940184309017780⟩ ⟨false, 0⟩ ⟨false,
  2127194823321965507063763389552999201002078287974797057152645264735030093814⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_346_800 : bothSeg evalE (oGrid.idx 346) (oGrid.dm 346) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 346) oGrid.kl oGrid.kr 400 800 ⟨false,
  2127194823321965507063763389552999201002078287974797057152645264735030093814⟩ ⟨false, 0⟩ ⟨false,
  2382161207564703181489342358643357702950330813060922207965002692517735125116⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_346_1200 : bothSeg evalE (oGrid.idx 346) (oGrid.dm 346) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 346) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2382161207564703181489342358643357702950330813060922207965002692517735125116⟩ ⟨false, 0⟩ ⟨false,
  2359053062460869537148864422880746197675698940381431598274272511716498748444⟩ ⟨false,
  36017184270650570908864306914676562152281525568305735810804187122941465714⟩ = true := by
  decide +kernel

theorem b_346_1600 : bothSeg evalE (oGrid.idx 346) (oGrid.dm 346) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 346) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2359053062460869537148864422880746197675698940381431598274272511716498748444⟩ ⟨false,
  36017184270650570908864306914676562152281525568305735810804187122941465714⟩ ⟨false,
  2205473339478535025689878197480835906739902535767382867928294690821416159066⟩ ⟨false,
  189596907252985082367850532314586853088077930182354466156782008018024055092⟩ = true := by
  decide +kernel

theorem b_346_2000 : bothSeg evalE (oGrid.idx 346) (oGrid.dm 346) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 346) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2205473339478535025689878197480835906739902535767382867928294690821416159066⟩ ⟨false,
  189596907252985082367850532314586853088077930182354466156782008018024055092⟩ ⟨false,
  2203792193657638366507102838615824934690002635028681036601701957747386149624⟩ ⟨false,
  198315042089170382664803304116006608693193461144442938377496573429627698788⟩ = true := by
  decide +kernel

theorem b_346_2400 : bothLoop evalE (oGrid.idx 346) (oGrid.dm 346) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 346) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2203792193657638366507102838615824934690002635028681036601701957747386149624⟩ ⟨false,
  198315042089170382664803304116006608693193461144442938377496573429627698788⟩ = true := by
  decide +kernel

theorem o_row_346 : oGrid.row evalE 346 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_346_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_346_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_346_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_346_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_346_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_346_2000).1
    (bothLoop_sound b_346_2400).1))))))

theorem n_row_346 : nGrid.row evalE 346 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_346_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_346_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_346_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_346_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_346_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_346_2000).2 (bothLoop_sound b_346_2400).2))))))

theorem b_347_0 : bothSeg evalE (oGrid.idx 347) (oGrid.dm 347) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 347) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1319681509979825247364407296191010569174895323803114935007648552971430967452⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_347_400 : bothSeg evalE (oGrid.idx 347) (oGrid.dm 347) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 347) oGrid.kl oGrid.kr 400 400 ⟨false,
  1319681509979825247364407296191010569174895323803114935007648552971430967452⟩ ⟨false, 0⟩ ⟨false,
  2117129085891600516419963321777111372857498518985388589877948181770733784762⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_347_800 : bothSeg evalE (oGrid.idx 347) (oGrid.dm 347) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 347) oGrid.kl oGrid.kr 400 800 ⟨false,
  2117129085891600516419963321777111372857498518985388589877948181770733784762⟩ ⟨false, 0⟩ ⟨false,
  2370467593343130734924127555874986672072097962374646242690996794052591560610⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_347_1200 : bothSeg evalE (oGrid.idx 347) (oGrid.dm 347) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 347) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2370467593343130734924127555874986672072097962374646242690996794052591560610⟩ ⟨false, 0⟩ ⟨false,
  2346878963779740474948951975658527828942916801144359436575766934453070172882⟩ ⟨false,
  36267906598834133252036846173872223914163649868486569207888376810450363862⟩ = true := by
  decide +kernel

theorem b_347_1600 : bothSeg evalE (oGrid.idx 347) (oGrid.dm 347) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 347) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2346878963779740474948951975658527828942916801144359436575766934453070172882⟩ ⟨false,
  36267906598834133252036846173872223914163649868486569207888376810450363862⟩ ⟨false,
  2193611464054739764691617035486124488995226613727986767236266941274170374878⟩ ⟨false,
  189535406323834843509371786346275563861853837284859238547388369989350161866⟩ = true := by
  decide +kernel

theorem b_347_2000 : bothSeg evalE (oGrid.idx 347) (oGrid.dm 347) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 347) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2193611464054739764691617035486124488995226613727986767236266941274170374878⟩ ⟨false,
  189535406323834843509371786346275563861853837284859238547388369989350161866⟩ ⟨false,
  2192029920473599746346064947514184030085257117205189024118162904544776966114⟩ ⟨false,
  198168565541826262490174566565784814378542608689843510176688496472760764386⟩ = true := by
  decide +kernel

theorem b_347_2400 : bothLoop evalE (oGrid.idx 347) (oGrid.dm 347) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 347) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2192029920473599746346064947514184030085257117205189024118162904544776966114⟩ ⟨false,
  198168565541826262490174566565784814378542608689843510176688496472760764386⟩ = true := by
  decide +kernel

theorem o_row_347 : oGrid.row evalE 347 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_347_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_347_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_347_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_347_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_347_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_347_2000).1
    (bothLoop_sound b_347_2400).1))))))

theorem n_row_347 : nGrid.row evalE 347 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_347_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_347_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_347_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_347_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_347_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_347_2000).2 (bothLoop_sound b_347_2400).2))))))

end SandierSerfaty.CertData.Box

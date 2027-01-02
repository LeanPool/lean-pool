/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Panels

/-! # Panel Moves181 -/

@[expose] public section

namespace Sun273568.Panels

/-- Rotation entry 2500 in the panel certificates modulo 181. -/
noncomputable def e181x2500 : Entry :=
  ⟨((535,-1130,2410),(-1390,-2215,-730),(-2270,1090,1015)),1,0,166⟩
/-- Rotation entry 2501 in the panel certificates modulo 181. -/
noncomputable def e181x2501 : Entry := ⟨((1705,-2102,214),(-710,-311,2602),(1990,1690,745)),1,5,18⟩
/-- Rotation entry 2502 in the panel certificates modulo 181. -/
noncomputable def e181x2502 : Entry :=
  ⟨((-1790,1390,1495),(-455,-2210,1510),(-1990,-745,-1690)),1,0,20⟩
/-- Rotation entry 2503 in the panel certificates modulo 181. -/
noncomputable def e181x2503 : Entry :=
  ⟨((-675,-1500,2160),(-1200,2160,1125),(2340,675,1200)),0,0,113⟩
/-- Rotation entry 2504 in the panel certificates modulo 181. -/
noncomputable def e181x2504 : Entry :=
  ⟨((-2160,675,1500),(-1200,-2340,-675),(1125,-1200,2160)),0,0,116⟩
/-- Rotation entry 2505 in the panel certificates modulo 181. -/
noncomputable def e181x2505 : Entry :=
  ⟨((-2160,-795,1440),(-1125,2448,-336),(1200,864,2277)),0,5,20⟩
/-- Rotation entry 2506 in the panel certificates modulo 181. -/
noncomputable def e181x2506 : Entry :=
  ⟨((-1440,-795,2160),(1620,-2160,285),(1635,1440,1620)),0,0,40⟩
/-- Rotation entry 2507 in the panel certificates modulo 181. -/
noncomputable def e181x2507 : Entry := ⟨((180,-1635,2160),(2685,-180,-360),(360,2160,1605)),0,0,47⟩
/-- Rotation entry 2508 in the panel certificates modulo 181. -/
noncomputable def e181x2508 : Entry :=
  ⟨((-675,2340,1200),(2160,1200,-1125),(1500,-675,2160)),0,0,107⟩
/-- Rotation entry 2509 in the panel certificates modulo 181. -/
noncomputable def e181x2509 : Entry := ⟨((-660,2475,900),(2475,900,-660),(900,-660,2475)),0,0,122⟩
/-- Rotation entry 2510 in the panel certificates modulo 181. -/
noncomputable def e181x2510 : Entry :=
  ⟨((-2340,-180,1365),(1260,-1365,1980),(555,2340,1260)),0,0,135⟩
/-- Rotation entry 2511 in the panel certificates modulo 181. -/
noncomputable def e181x2511 : Entry := ⟨((900,2013,1584),(2475,-1116,12),(660,1440,-2205)),0,5,94⟩
/-- Rotation entry 2512 in the panel certificates modulo 181. -/
noncomputable def e181x2512 : Entry := ⟨((180,2160,-1635),(2685,-360,-180),(360,1605,2160)),0,0,45⟩
/-- Rotation entry 2513 in the panel certificates modulo 181. -/
noncomputable def e181x2513 : Entry := ⟨((1810,1810,-905),(1991,-1810,362),(362,905,2534)),1,3,0⟩
/-- Rotation entry 2514 in the panel certificates modulo 181. -/
noncomputable def e181x2514 : Entry := ⟨((1991,1810,362),(1810,-1810,-905),(362,-905,2534)),3,3,0⟩
/-- Rotation entry 2515 in the panel certificates modulo 181. -/
noncomputable def e181x2515 : Entry :=
  ⟨((-1605,2160,-360),(-2160,-1635,-180),(360,-180,-2685)),0,0,7⟩
/-- Rotation entry 2516 in the panel certificates modulo 181. -/
noncomputable def e181x2516 : Entry :=
  ⟨((-795,2160,1440),(2160,-285,1620),(1440,1620,-1635)),0,0,21⟩
/-- Rotation entry 2517 in the panel certificates modulo 181. -/
noncomputable def e181x2517 : Entry := ⟨((960,315,-2520),(2205,-1440,660),(1260,2280,765)),0,0,85⟩
/-- Rotation entry 2518 in the panel certificates modulo 181. -/
noncomputable def e181x2518 : Entry :=
  ⟨((-1260,2205,-960),(-2280,-1440,-315),(765,-660,-2520)),0,0,92⟩
/-- Rotation entry 2519 in the panel certificates modulo 181. -/
noncomputable def e181x2519 : Entry := ⟨((315,1440,-2280),(960,-2205,-1260),(2520,660,765)),0,0,99⟩
/-- Rotation entry 2520 in the panel certificates modulo 181. -/
noncomputable def e181x2520 : Entry := ⟨((315,2280,1440),(2520,-765,660),(-960,-1260,2205)),0,0,102⟩
/-- Rotation entry 2521 in the panel certificates modulo 181. -/
noncomputable def e181x2521 : Entry :=
  ⟨((-1365,1260,-1980),(-2340,-555,1260),(180,2340,1365)),0,0,140⟩
/-- Rotation entry 2522 in the panel certificates modulo 181. -/
noncomputable def e181x2522 : Entry :=
  ⟨((-1365,1980,-1260),(180,-1365,-2340),(2340,1260,-555)),0,0,151⟩
/-- Rotation entry 2523 in the panel certificates modulo 181. -/
noncomputable def e181x2523 : Entry := ⟨((2040,-360,-1755),(1620,-765,2040),(765,2580,360)),0,0,159⟩
/-- Rotation entry 2524 in the panel certificates modulo 181. -/
noncomputable def e181x2524 : Entry :=
  ⟨((-2040,1620,765),(-1755,-2040,-360),(-360,765,-2580)),0,0,176⟩
/-- Rotation entry 2525 in the panel certificates modulo 181. -/
noncomputable def e181x2525 : Entry :=
  ⟨((-1690,1145,-1790),(2105,590,-1610),(290,2390,1255)),2,0,29⟩
/-- Rotation entry 2526 in the panel certificates modulo 181. -/
noncomputable def e181x2526 : Entry := ⟨((670,-290,2615),(-490,-2665,-170),(2585,-430,-710)),2,0,40⟩
/-- Rotation entry 2527 in the panel certificates modulo 181. -/
noncomputable def e181x2527 : Entry :=
  ⟨((1810,1705,-1090),(905,-1990,-1610),(1810,-710,1895)),2,0,53⟩
/-- Rotation entry 2528 in the panel certificates modulo 181. -/
noncomputable def e181x2528 : Entry := ⟨((1250,950,2215),(2375,-910,-950),(410,2375,-1250)),2,0,55⟩
/-- Rotation entry 2529 in the panel certificates modulo 181. -/
noncomputable def e181x2529 : Entry := ⟨((-215,1150,2450),(2650,-410,425),(-550,-2425,1090)),2,0,77⟩
/-- Rotation entry 2530 in the panel certificates modulo 181. -/
noncomputable def e181x2530 : Entry :=
  ⟨((730,2215,-1390),(2410,-1130,-535),(1015,1090,2270)),2,0,177⟩
/-- Rotation entry 2531 in the panel certificates modulo 181. -/
noncomputable def e181x2531 : Entry := ⟨((2592,675,444),(285,-2160,1620),(-756,1500,2133)),0,3,14⟩
/-- Rotation entry 2532 in the panel certificates modulo 181. -/
noncomputable def e181x2532 : Entry := ⟨((2604,765,-72),(-180,360,-2685),(747,-2580,-396)),0,3,44⟩
/-- Rotation entry 2533 in the panel certificates modulo 181. -/
noncomputable def e181x2533 : Entry :=
  ⟨((-360,2160,1605),(-1467,1200,-1944),(2256,1125,-1008)),0,3,50⟩
/-- Rotation entry 2534 in the panel certificates modulo 181. -/
noncomputable def e181x2534 : Entry := ⟨((-2283,1260,-756),(1260,960,-2205),(756,2205,1392)),0,3,63⟩
/-- Rotation entry 2535 in the panel certificates modulo 181. -/
noncomputable def e181x2535 : Entry := ⟨((2628,555,396),(675,-2340,-1200),(96,1260,-2403)),0,3,107⟩
/-- Rotation entry 2536 in the panel certificates modulo 181. -/
noncomputable def e181x2536 : Entry :=
  ⟨((-1836,1635,-1152),(1323,-180,-2364),(1500,2160,675)),0,3,110⟩
/-- Rotation entry 2537 in the panel certificates modulo 181. -/
noncomputable def e181x2537 : Entry := ⟨((-396,-555,2628),(2403,-1260,96),(1200,2340,675)),0,3,116⟩
/-- Rotation entry 2538 in the panel certificates modulo 181. -/
noncomputable def e181x2538 : Entry := ⟨((-2376,765,1068),(-900,660,-2475),(957,2520,324)),0,3,122⟩
/-- Rotation entry 2539 in the panel certificates modulo 181. -/
noncomputable def e181x2539 : Entry :=
  ⟨((1173,1620,1836),(-1836,-765,1848),(-1620,2040,-765)),0,3,169⟩
/-- Rotation entry 2540 in the panel certificates modulo 181. -/
noncomputable def e181x2540 : Entry :=
  ⟨((-837,2160,1416),(-1584,-1605,1512),(-2040,360,-1755)),0,3,170⟩
/-- Rotation entry 2541 in the panel certificates modulo 181. -/
noncomputable def e181x2541 : Entry := ⟨((-1810,905,-1810),(-1810,362,1991),(905,2534,362)),1,5,0⟩
/-- Rotation entry 2542 in the panel certificates modulo 181. -/
noncomputable def e181x2542 : Entry := ⟨((180,2160,1635),(2685,-360,180),(-360,-1605,2160)),0,0,46⟩
/-- Rotation entry 2543 in the panel certificates modulo 181. -/
noncomputable def e181x2543 : Entry := ⟨((180,1635,2160),(2685,180,-360),(-360,2160,-1605)),0,0,49⟩
/-- Rotation entry 2544 in the panel certificates modulo 181. -/
noncomputable def e181x2544 : Entry :=
  ⟨((-2280,1260,-765),(315,-960,-2520),(1440,2205,-660)),0,0,97⟩
/-- Rotation entry 2545 in the panel certificates modulo 181. -/
noncomputable def e181x2545 : Entry :=
  ⟨((-180,-1365,2340),(-2340,1260,555),(1365,1980,1260)),0,0,144⟩
/-- Rotation entry 2546 in the panel certificates modulo 181. -/
noncomputable def e181x2546 : Entry := ⟨((765,-360,2580),(2040,1755,-360),(-1620,2040,765)),0,0,163⟩
/-- Rotation entry 2547 in the panel certificates modulo 181. -/
noncomputable def e181x2547 : Entry :=
  ⟨((-2170,1490,-665),(-1610,-2135,470),(-265,770,2590)),2,0,14⟩
/-- Rotation entry 2548 in the panel certificates modulo 181. -/
noncomputable def e181x2548 : Entry := ⟨((550,2650,215),(2425,-410,-1150),(1090,-425,2450)),2,0,18⟩
/-- Rotation entry 2549 in the panel certificates modulo 181. -/
noncomputable def e181x2549 : Entry :=
  ⟨((-1810,1895,-710),(-1810,-1090,1705),(905,1610,1990)),2,0,54⟩
/-- Rotation entry 2550 in the panel certificates modulo 181. -/
noncomputable def e181x2550 : Entry := ⟨((-2450,1150,215),(-1090,-2425,550),(425,410,2650)),2,0,63⟩
/-- Rotation entry 2551 in the panel certificates modulo 181. -/
noncomputable def e181x2551 : Entry :=
  ⟨((-2185,1610,70),(-1330,-1735,-1610),(910,1330,-2185)),2,0,170⟩
/-- Rotation entry 2552 in the panel certificates modulo 181. -/
noncomputable def e181x2552 : Entry :=
  ⟨((1895,1810,-710),(1610,-905,1990),(1090,-1810,-1705)),4,0,11⟩
/-- Rotation entry 2553 in the panel certificates modulo 181. -/
noncomputable def e181x2553 : Entry := ⟨((2615,-290,670),(710,430,-2585),(170,2665,490)),4,0,14⟩
/-- Rotation entry 2554 in the panel certificates modulo 181. -/
noncomputable def e181x2554 : Entry :=
  ⟨((1790,1495,1390),(455,1510,-2210),(1990,-1690,-745)),4,0,15⟩
/-- Rotation entry 2555 in the panel certificates modulo 181. -/
noncomputable def e181x2555 : Entry :=
  ⟨((-265,2590,-770),(1610,-470,-2135),(-2170,-665,-1490)),4,0,18⟩
/-- Rotation entry 2556 in the panel certificates modulo 181. -/
noncomputable def e181x2556 : Entry :=
  ⟨((-470,2135,1610),(-665,1490,-2170),(-2590,-770,265)),4,0,40⟩
/-- Rotation entry 2557 in the panel certificates modulo 181. -/
noncomputable def e181x2557 : Entry := ⟨((-1865,110,1970),(410,-2630,535),(1930,665,1790)),4,0,44⟩
/-- Rotation entry 2558 in the panel certificates modulo 181. -/
noncomputable def e181x2558 : Entry :=
  ⟨((1790,1930,-665),(-535,-410,-2630),(1970,-1865,-110)),4,0,50⟩
/-- Rotation entry 2559 in the panel certificates modulo 181. -/
noncomputable def e181x2559 : Entry := ⟨((905,1990,-1610),(-1810,1705,1090),(1810,710,1895)),4,0,54⟩
/-- Rotation entry 2560 in the panel certificates modulo 181. -/
noncomputable def e181x2560 : Entry := ⟨((-2215,1510,430),(-1570,-2135,-590),(10,-730,2615)),4,0,57⟩
/-- Rotation entry 2561 in the panel certificates modulo 181. -/
noncomputable def e181x2561 : Entry :=
  ⟨((2105,1690,-290),(1610,-1790,1255),(590,-1145,-2390)),4,0,63⟩
/-- Rotation entry 2562 in the panel certificates modulo 181. -/
noncomputable def e181x2562 : Entry := ⟨((-215,2450,-1150),(550,-1090,-2425),(2650,425,410)),4,0,73⟩
/-- Rotation entry 2563 in the panel certificates modulo 181. -/
noncomputable def e181x2563 : Entry := ⟨((2630,-665,-110),(-410,-1930,1865),(535,1790,1970)),4,0,80⟩
/-- Rotation entry 2564 in the panel certificates modulo 181. -/
noncomputable def e181x2564 : Entry :=
  ⟨((-1690,1510,1495),(-745,-2210,1390),(-1990,-455,-1790)),4,0,85⟩
/-- Rotation entry 2565 in the panel certificates modulo 181. -/
noncomputable def e181x2565 : Entry := ⟨((1865,1930,-410),(110,-665,-2630),(1970,-1790,535)),4,0,94⟩
/-- Rotation entry 2566 in the panel certificates modulo 181. -/
noncomputable def e181x2566 : Entry :=
  ⟨((2270,535,1390),(-1090,-1130,2215),(-1015,2410,730)),4,0,116⟩
/-- Rotation entry 2567 in the panel certificates modulo 181. -/
noncomputable def e181x2567 : Entry :=
  ⟨((-1270,1510,-1865),(-2390,-985,830),(-215,2030,1790)),4,0,128⟩
/-- Rotation entry 2568 in the panel certificates modulo 181. -/
noncomputable def e181x2568 : Entry :=
  ⟨((2185,1610,-70),(1330,-1735,1610),(910,-1330,-2185)),4,0,166⟩
/-- Rotation entry 2569 in the panel certificates modulo 181. -/
noncomputable def e181x2569 : Entry := ⟨((110,2110,1705),(2695,110,-310),(310,-1705,2090)),4,0,170⟩
/-- Rotation entry 2570 in the panel certificates modulo 181. -/
noncomputable def e181x2570 : Entry :=
  ⟨((-535,2350,-1250),(-2650,-590,25),(-250,1225,2410)),4,0,177⟩
/-- Rotation entry 2571 in the panel certificates modulo 181. -/
noncomputable def e181x2571 : Entry :=
  ⟨((-1225,250,2410),(-590,-2650,-25),(2350,-535,1250)),4,0,181⟩
/-- Rotation entry 2572 in the panel certificates modulo 181. -/
noncomputable def e181x2572 : Entry :=
  ⟨((-1635,2160,180),(-1836,-1500,1323),(1152,675,2364)),0,3,29⟩
/-- Rotation entry 2573 in the panel certificates modulo 181. -/
noncomputable def e181x2573 : Entry := ⟨((0,285,2700),(-2172,-1620,171),(1629,-2160,228)),0,3,53⟩
/-- Rotation entry 2574 in the panel certificates modulo 181. -/
noncomputable def e181x2574 : Entry :=
  ⟨((2280,-765,1260),(612,-1620,-2091),(1341,2040,-1188)),0,3,55⟩
/-- Rotation entry 2575 in the panel certificates modulo 181. -/
noncomputable def e181x2575 : Entry :=
  ⟨((-1851,1440,1368),(-1440,315,-2280),(-1368,-2280,549)),0,3,77⟩
/-- Rotation entry 2576 in the panel certificates modulo 181. -/
noncomputable def e181x2576 : Entry := ⟨((2700,171,228),(0,2172,-1629),(-285,1620,2160)),0,5,15⟩
/-- Rotation entry 2577 in the panel certificates modulo 181. -/
noncomputable def e181x2577 : Entry :=
  ⟨((1635,2160,180),(1440,-1251,1932),(1620,-1068,-1899)),0,5,44⟩
/-- Rotation entry 2578 in the panel certificates modulo 181. -/
noncomputable def e181x2578 : Entry :=
  ⟨((-310,2222,-1529),(2090,-775,-1550),(-1705,-1354,-1622)),2,5,50⟩
/-- Rotation entry 2579 in the panel certificates modulo 181. -/
noncomputable def e181x2579 : Entry :=
  ⟨((-1810,1991,-362),(905,362,-2534),(-1810,-1810,-905)),2,5,0⟩
/-- Rotation entry 2580 in the panel certificates modulo 181. -/
noncomputable def e181x2580 : Entry := ⟨((2534,905,362),(362,-1810,1991),(905,-1810,-1810)),1,2,0⟩
/-- Rotation entry 2581 in the panel certificates modulo 181. -/
noncomputable def e181x2581 : Entry :=
  ⟨((-1991,1810,362),(-1810,-1810,-905),(-362,-905,2534)),2,2,0⟩
/-- Rotation entry 2582 in the panel certificates modulo 181. -/
noncomputable def e181x2582 : Entry := ⟨((-1810,1810,-905),(-1991,-1810,362),(-362,905,2534)),4,2,0⟩
/-- Rotation entry 2583 in the panel certificates modulo 181. -/
noncomputable def e181x2583 : Entry :=
  ⟨((1605,2160,-360),(2160,-1635,-180),(-360,-180,-2685)),0,0,2⟩
/-- Rotation entry 2584 in the panel certificates modulo 181. -/
noncomputable def e181x2584 : Entry :=
  ⟨((2160,795,1440),(1620,-1440,-1635),(-285,-2160,1620)),0,0,19⟩
/-- Rotation entry 2585 in the panel certificates modulo 181. -/
noncomputable def e181x2585 : Entry := ⟨((315,1440,2280),(2520,660,-765),(-960,2205,-1260)),0,0,57⟩
/-- Rotation entry 2586 in the panel certificates modulo 181. -/
noncomputable def e181x2586 : Entry := ⟨((-765,660,2520),(2280,1440,315),(-1260,2205,-960)),0,0,92⟩
/-- Rotation entry 2587 in the panel certificates modulo 181. -/
noncomputable def e181x2587 : Entry :=
  ⟨((-315,1440,-2280),(-960,-2205,-1260),(-2520,660,765)),0,0,98⟩
/-- Rotation entry 2588 in the panel certificates modulo 181. -/
noncomputable def e181x2588 : Entry := ⟨((-660,900,2475),(2475,-660,900),(900,2475,-660)),0,0,105⟩
/-- Rotation entry 2589 in the panel certificates modulo 181. -/
noncomputable def e181x2589 : Entry :=
  ⟨((1260,2340,-555),(1365,-180,2340),(-1980,1365,1260)),0,0,142⟩
/-- Rotation entry 2590 in the panel certificates modulo 181. -/
noncomputable def e181x2590 : Entry :=
  ⟨((-360,2040,-1755),(-2580,-765,-360),(-765,1620,2040)),0,0,182⟩
/-- Rotation entry 2591 in the panel certificates modulo 181. -/
noncomputable def e181x2591 : Entry :=
  ⟨((1895,1810,710),(-1090,1810,-1705),(-1610,905,1990)),3,0,10⟩
/-- Rotation entry 2592 in the panel certificates modulo 181. -/
noncomputable def e181x2592 : Entry :=
  ⟨((-1705,1810,-1090),(-710,-1810,-1895),(-1990,-905,1610)),3,0,11⟩
/-- Rotation entry 2593 in the panel certificates modulo 181. -/
noncomputable def e181x2593 : Entry :=
  ⟨((-1990,745,-1690),(-1790,-1390,1495),(-455,2210,1510)),3,0,14⟩
/-- Rotation entry 2594 in the panel certificates modulo 181. -/
noncomputable def e181x2594 : Entry :=
  ⟨((-550,2650,215),(-2425,-410,-1150),(-1090,-425,2450)),3,0,15⟩
/-- Rotation entry 2595 in the panel certificates modulo 181. -/
noncomputable def e181x2595 : Entry :=
  ⟨((1690,1145,-1790),(-2105,590,-1610),(-290,2390,1255)),3,0,44⟩
/-- Rotation entry 2596 in the panel certificates modulo 181. -/
noncomputable def e181x2596 : Entry := ⟨((2090,775,1550),(775,-2590,250),(1550,250,-2215)),3,0,47⟩
/-- Rotation entry 2597 in the panel certificates modulo 181. -/
noncomputable def e181x2597 : Entry := ⟨((1490,1015,2030),(2030,490,-1735),(1015,-2470,490)),3,0,50⟩
/-- Rotation entry 2598 in the panel certificates modulo 181. -/
noncomputable def e181x2598 : Entry :=
  ⟨((-1810,1705,-1090),(-905,-1990,-1610),(-1810,-710,1895)),3,0,53⟩
/-- Rotation entry 2599 in the panel certificates modulo 181. -/
noncomputable def e181x2599 : Entry :=
  ⟨((1810,1895,-710),(1810,-1090,1705),(-905,1610,1990)),3,0,54⟩
/-- Rotation entry 2600 in the panel certificates modulo 181. -/
noncomputable def e181x2600 : Entry := ⟨((-1790,1970,535),(-665,110,-2630),(1930,1865,-410)),3,0,55⟩
/-- Rotation entry 2601 in the panel certificates modulo 181. -/
noncomputable def e181x2601 : Entry :=
  ⟨((-1250,950,2215),(-2375,-910,-950),(-410,2375,-1250)),3,0,62⟩
/-- Rotation entry 2602 in the panel certificates modulo 181. -/
noncomputable def e181x2602 : Entry :=
  ⟨((-430,2215,-1510),(2615,10,-730),(-590,-1570,-2135)),3,0,63⟩
/-- Rotation entry 2603 in the panel certificates modulo 181. -/
noncomputable def e181x2603 : Entry := ⟨((2450,1150,215),(1090,-2425,550),(-425,410,2650)),3,0,70⟩
/-- Rotation entry 2604 in the panel certificates modulo 181. -/
noncomputable def e181x2604 : Entry := ⟨((215,1150,2450),(-2650,-410,425),(550,-2425,1090)),3,0,72⟩
/-- Rotation entry 2605 in the panel certificates modulo 181. -/
noncomputable def e181x2605 : Entry :=
  ⟨((1255,1610,-1790),(290,-2105,-1690),(-2390,590,-1145)),3,0,73⟩
/-- Rotation entry 2606 in the panel certificates modulo 181. -/
noncomputable def e181x2606 : Entry := ⟨((1510,-430,2215),(-2135,590,1570),(730,2615,10)),3,0,76⟩
/-- Rotation entry 2607 in the panel certificates modulo 181. -/
noncomputable def e181x2607 : Entry := ⟨((2210,1270,935),(1430,-935,-2110),(665,-2210,1430)),3,0,77⟩
/-- Rotation entry 2608 in the panel certificates modulo 181. -/
noncomputable def e181x2608 : Entry := ⟨((310,2585,-770),(2530,-10,985),(935,-830,-2410)),3,0,80⟩
/-- Rotation entry 2609 in the panel certificates modulo 181. -/
noncomputable def e181x2609 : Entry := ⟨((2215,1250,-950),(950,-2375,-910),(1250,-410,2375)),3,0,85⟩
/-- Rotation entry 2610 in the panel certificates modulo 181. -/
noncomputable def e181x2610 : Entry :=
  ⟨((-950,1250,2215),(-2375,410,-1250),(-910,-2375,950)),3,0,87⟩
/-- Rotation entry 2611 in the panel certificates modulo 181. -/
noncomputable def e181x2611 : Entry := ⟨((-1790,455,1990),(1495,-1510,1690),(1390,2210,745)),3,0,94⟩
/-- Rotation entry 2612 in the panel certificates modulo 181. -/
noncomputable def e181x2612 : Entry :=
  ⟨((1865,1510,-1270),(830,985,2390),(-1790,2030,-215)),3,0,116⟩
/-- Rotation entry 2613 in the panel certificates modulo 181. -/
noncomputable def e181x2613 : Entry :=
  ⟨((-985,1510,2030),(-830,1865,-1790),(2390,1270,215)),3,0,119⟩
/-- Rotation entry 2614 in the panel certificates modulo 181. -/
noncomputable def e181x2614 : Entry :=
  ⟨((-1015,2410,-730),(-1090,-1130,-2215),(2270,535,-1390)),3,0,126⟩
/-- Rotation entry 2615 in the panel certificates modulo 181. -/
noncomputable def e181x2615 : Entry :=
  ⟨((110,2110,-1705),(-2695,-110,-310),(310,-1705,-2090)),3,0,159⟩
/-- Rotation entry 2616 in the panel certificates modulo 181. -/
noncomputable def e181x2616 : Entry := ⟨((-2410,1225,-250),(-1250,-2350,535),(25,590,2650)),3,0,166⟩
/-- Rotation entry 2617 in the panel certificates modulo 181. -/
noncomputable def e181x2617 : Entry :=
  ⟨((-730,2215,-1390),(-2410,-1130,-535),(-1015,1090,2270)),3,0,172⟩
/-- Rotation entry 2618 in the panel certificates modulo 181. -/
noncomputable def e181x2618 : Entry :=
  ⟨((-1330,2185,-910),(-1735,-1610,-1330),(1610,70,-2185)),3,0,180⟩
/-- Rotation entry 2619 in the panel certificates modulo 181. -/
noncomputable def e181x2619 : Entry :=
  ⟨((-110,-310,2695),(-1705,-2090,-310),(-2110,1705,110)),3,0,181⟩
/-- Rotation entry 2620 in the panel certificates modulo 181. -/
noncomputable def e181x2620 : Entry :=
  ⟨((1620,1635,-1440),(1068,-2160,-1251),(1899,-180,1932)),0,2,18⟩
/-- Rotation entry 2621 in the panel certificates modulo 181. -/
noncomputable def e181x2621 : Entry :=
  ⟨((-144,2280,-1467),(-795,-1440,-2160),(2592,-315,-744)),0,2,26⟩
/-- Rotation entry 2622 in the panel certificates modulo 181. -/
noncomputable def e181x2622 : Entry := ⟨((180,360,-2685),(-2604,765,-72),(747,2580,396)),0,2,29⟩
/-- Rotation entry 2623 in the panel certificates modulo 181. -/
noncomputable def e181x2623 : Entry :=
  ⟨((-1635,1440,1620),(-2124,-660,-1557),(432,2205,-1524)),0,2,33⟩
/-- Rotation entry 2624 in the panel certificates modulo 181. -/
noncomputable def e181x2624 : Entry :=
  ⟨((2133,1500,-756),(-444,-675,-2592),(1620,-2160,285)),0,2,40⟩
/-- Rotation entry 2625 in the panel certificates modulo 181. -/
noncomputable def e181x2625 : Entry := ⟨((2628,-555,-396),(-96,1260,-2403),(675,2340,1200)),0,2,114⟩
/-- Rotation entry 2626 in the panel certificates modulo 181. -/
noncomputable def e181x2626 : Entry := ⟨((938,1225,2234),(730,-2410,1015),(2441,250,-1162)),3,2,107⟩
/-- Rotation entry 2627 in the panel certificates modulo 181. -/
noncomputable def e181x2627 : Entry := ⟨((2327,550,1286),(586,-2650,73),(-1270,-215,2390)),3,2,122⟩
/-- Rotation entry 2628 in the panel certificates modulo 181. -/
noncomputable def e181x2628 : Entry :=
  ⟨((1858,1430,1369),(1705,-2110,-110),(1006,935,-2342)),3,2,177⟩
/-- Rotation entry 2629 in the panel certificates modulo 181. -/
noncomputable def e181x2629 : Entry :=
  ⟨((1605,-360,2160),(2160,-180,-1635),(-360,-2685,-180)),0,0,5⟩
/-- Rotation entry 2630 in the panel certificates modulo 181. -/
noncomputable def e181x2630 : Entry :=
  ⟨((1440,2160,-795),(-1620,285,-2160),(-1635,1620,1440)),0,0,31⟩
/-- Rotation entry 2631 in the panel certificates modulo 181. -/
noncomputable def e181x2631 : Entry :=
  ⟨((-1440,2160,-795),(1620,285,-2160),(1635,1620,1440)),0,0,42⟩
/-- Rotation entry 2632 in the panel certificates modulo 181. -/
noncomputable def e181x2632 : Entry := ⟨((-1550,2215,250),(-2090,-1550,775),(775,250,2590)),1,0,46⟩
/-- Rotation entry 2633 in the panel certificates modulo 181. -/
noncomputable def e181x2633 : Entry := ⟨((-1550,250,2215),(-2090,775,-1550),(775,2590,250)),1,0,49⟩
/-- Rotation entry 2634 in the panel certificates modulo 181. -/
noncomputable def e181x2634 : Entry :=
  ⟨((905,1610,-1990),(1810,-1895,-710),(1810,1090,1705)),1,0,53⟩
/-- Rotation entry 2635 in the panel certificates modulo 181. -/
noncomputable def e181x2635 : Entry :=
  ⟨((1810,1705,1090),(-905,1990,-1610),(1810,-710,-1895)),1,0,54⟩
/-- Rotation entry 2636 in the panel certificates modulo 181. -/
noncomputable def e181x2636 : Entry :=
  ⟨((590,1145,2390),(-2105,1690,-290),(-1610,-1790,1255)),1,0,70⟩
/-- Rotation entry 2637 in the panel certificates modulo 181. -/
noncomputable def e181x2637 : Entry := ⟨((1570,10,2215),(2135,-730,-1510),(590,2615,-430)),1,0,151⟩
/-- Rotation entry 2638 in the panel certificates modulo 181. -/
noncomputable def e181x2638 : Entry :=
  ⟨((70,-1610,2185),(1610,-1735,-1330),(2185,1330,910)),1,0,177⟩
/-- Rotation entry 2639 in the panel certificates modulo 181. -/
noncomputable def e181x2639 : Entry := ⟨((-315,2520,960),(-960,-1008,2331),(2520,-69,1008)),0,5,62⟩
/-- Rotation entry 2640 in the panel certificates modulo 181. -/
noncomputable def e181x2640 : Entry :=
  ⟨((1440,2205,-660),(-1635,432,-2124),(-1620,1524,1557)),0,5,97⟩
/-- Rotation entry 2641 in the panel certificates modulo 181. -/
noncomputable def e181x2641 : Entry :=
  ⟨((-1255,290,2390),(-1610,-2105,-590),(-1790,1690,-1145)),1,0,50⟩
/-- Rotation entry 2642 in the panel certificates modulo 181. -/
noncomputable def e181x2642 : Entry :=
  ⟨((-665,-470,2590),(-1490,-2135,-770),(-2170,1610,-265)),1,0,107⟩
/-- Rotation entry 2643 in the panel certificates modulo 181. -/
noncomputable def e181x2643 : Entry :=
  ⟨((265,2590,-770),(-1610,-470,-2135),(2170,-665,-1490)),1,0,15⟩
/-- Rotation entry 2644 in the panel certificates modulo 181. -/
noncomputable def e181x2644 : Entry := ⟨((10,985,2530),(-830,2410,-935),(2585,770,-310)),1,0,55⟩
/-- Rotation entry 2645 in the panel certificates modulo 181. -/
noncomputable def e181x2645 : Entry := ⟨((935,1430,-2110),(2210,665,1430),(-1270,2210,935)),1,0,57⟩
/-- Rotation entry 2646 in the panel certificates modulo 181. -/
noncomputable def e181x2646 : Entry :=
  ⟨((-1270,215,2390),(-1865,-1790,-830),(-1510,2030,-985)),1,0,106⟩
/-- Rotation entry 2647 in the panel certificates modulo 181. -/
noncomputable def e181x2647 : Entry := ⟨((170,-490,2665),(-710,-2585,-430),(-2615,670,290)),2,0,15⟩
/-- Rotation entry 2648 in the panel certificates modulo 181. -/
noncomputable def e181x2648 : Entry :=
  ⟨((1255,-290,2390),(-1790,1690,1145),(1610,2105,-590)),2,0,49⟩
/-- Rotation entry 2649 in the panel certificates modulo 181. -/
noncomputable def e181x2649 : Entry := ⟨((-765,360,2580),(-2520,579,-828),(-660,-2628,171)),0,5,169⟩
/-- Rotation entry 2650 in the panel certificates modulo 181. -/
noncomputable def e181x2650 : Entry := ⟨((775,2590,250),(2090,-775,1550),(1550,-250,-2215)),1,0,49⟩
/-- Rotation entry 2651 in the panel certificates modulo 181. -/
noncomputable def e181x2651 : Entry := ⟨((1510,1690,1495),(-2210,745,1390),(455,-1990,1790)),1,0,97⟩
/-- Rotation entry 2652 in the panel certificates modulo 181. -/
noncomputable def e181x2652 : Entry :=
  ⟨((-2270,1090,1015),(-1390,-2215,-730),(535,-1130,2410)),1,0,166⟩
/-- Rotation entry 2653 in the panel certificates modulo 181. -/
noncomputable def e181x2653 : Entry := ⟨((315,2520,960),(960,-1008,2331),(-2520,-69,1008)),0,5,55⟩
/-- Rotation entry 2654 in the panel certificates modulo 181. -/
noncomputable def e181x2654 : Entry := ⟨((360,2580,765),(2685,-396,72),(180,747,-2604)),0,5,177⟩
/-- Rotation entry 2655 in the panel certificates modulo 181. -/
noncomputable def e181x2655 : Entry := ⟨((765,2580,-360),(2040,-360,1755),(-1620,765,2040)),0,0,170⟩
/-- Rotation entry 2656 in the panel certificates modulo 181. -/
noncomputable def e181x2656 : Entry :=
  ⟨((-1790,1495,1390),(-455,1510,-2210),(-1990,-1690,-745)),1,0,18⟩
/-- Rotation entry 2657 in the panel certificates modulo 181. -/
noncomputable def e181x2657 : Entry := ⟨((-2520,-69,1008),(960,-1008,2331),(315,2520,960)),0,5,55⟩
/-- Rotation entry 2658 in the panel certificates modulo 181. -/
noncomputable def e181x2658 : Entry :=
  ⟨((-1810,362,1991),(-905,-2534,-362),(-1810,905,-1810)),1,5,0⟩
/-- Rotation entry 2659 in the panel certificates modulo 181. -/
noncomputable def e181x2659 : Entry :=
  ⟨((-1605,-360,2160),(-2160,-180,-1635),(360,-2685,-180)),0,0,4⟩
/-- Rotation entry 2660 in the panel certificates modulo 181. -/
noncomputable def e181x2660 : Entry :=
  ⟨((-795,1440,2160),(2160,1620,-285),(1440,-1635,1620)),0,0,23⟩
/-- Rotation entry 2661 in the panel certificates modulo 181. -/
noncomputable def e181x2661 : Entry := ⟨((660,1440,2205),(765,-2280,1260),(2520,315,-960)),0,0,64⟩
/-- Rotation entry 2662 in the panel certificates modulo 181. -/
noncomputable def e181x2662 : Entry :=
  ⟨((-2205,-960,1260),(-1440,315,-2280),(-660,2520,765)),0,0,77⟩
/-- Rotation entry 2663 in the panel certificates modulo 181. -/
noncomputable def e181x2663 : Entry := ⟨((-1440,660,2205),(315,-2520,960),(2280,765,1260)),0,0,96⟩
/-- Rotation entry 2664 in the panel certificates modulo 181. -/
noncomputable def e181x2664 : Entry :=
  ⟨((-2280,765,1260),(-1440,-660,-2205),(-315,-2520,960)),0,0,101⟩
/-- Rotation entry 2665 in the panel certificates modulo 181. -/
noncomputable def e181x2665 : Entry :=
  ⟨((-2160,-1500,675),(-1200,675,-2340),(-1125,2160,1200)),0,0,115⟩
/-- Rotation entry 2666 in the panel certificates modulo 181. -/
noncomputable def e181x2666 : Entry :=
  ⟨((-2160,675,-1500),(-1200,-2340,675),(-1125,1200,2160)),0,0,126⟩
/-- Rotation entry 2667 in the panel certificates modulo 181. -/
noncomputable def e181x2667 : Entry :=
  ⟨((675,2160,-1500),(1200,1125,2160),(-2340,1200,675)),0,0,130⟩
/-- Rotation entry 2668 in the panel certificates modulo 181. -/
noncomputable def e181x2668 : Entry :=
  ⟨((-1260,2340,-555),(-1980,-1365,-1260),(1365,180,-2340)),0,0,143⟩
/-- Rotation entry 2669 in the panel certificates modulo 181. -/
noncomputable def e181x2669 : Entry :=
  ⟨((1260,-555,2340),(1365,2340,-180),(-1980,1260,1365)),0,0,148⟩
/-- Rotation entry 2670 in the panel certificates modulo 181. -/
noncomputable def e181x2670 : Entry :=
  ⟨((-1260,-555,2340),(-1980,-1260,-1365),(1365,-2340,180)),0,0,153⟩
/-- Rotation entry 2671 in the panel certificates modulo 181. -/
noncomputable def e181x2671 : Entry :=
  ⟨((-775,2590,250),(-2090,-775,1550),(-1550,-250,-2215)),4,0,48⟩
/-- Rotation entry 2672 in the panel certificates modulo 181. -/
noncomputable def e181x2672 : Entry :=
  ⟨((-905,1610,-1990),(-1810,-1895,-710),(-1810,1090,1705)),4,0,53⟩
/-- Rotation entry 2673 in the panel certificates modulo 181. -/
noncomputable def e181x2673 : Entry :=
  ⟨((-1810,1705,1090),(905,1990,-1610),(-1810,-710,-1895)),4,0,54⟩
/-- Rotation entry 2674 in the panel certificates modulo 181. -/
noncomputable def e181x2674 : Entry :=
  ⟨((-2210,665,1430),(-935,1430,-2110),(-1270,-2210,-935)),4,0,60⟩
/-- Rotation entry 2675 in the panel certificates modulo 181. -/
noncomputable def e181x2675 : Entry :=
  ⟨((2110,935,1430),(1430,-2210,-665),(-935,-1270,2210)),4,0,70⟩
/-- Rotation entry 2676 in the panel certificates modulo 181. -/
noncomputable def e181x2676 : Entry := ⟨((-1510,2215,430),(-730,10,-2615),(2135,1570,-590)),4,0,72⟩
/-- Rotation entry 2677 in the panel certificates modulo 181. -/
noncomputable def e181x2677 : Entry := ⟨((-1510,430,2215),(-730,-2615,10),(2135,-590,1570)),4,0,82⟩
/-- Rotation entry 2678 in the panel certificates modulo 181. -/
noncomputable def e181x2678 : Entry :=
  ⟨((2110,1430,935),(1430,-665,-2210),(-935,2210,-1270)),4,0,89⟩
/-- Rotation entry 2679 in the panel certificates modulo 181. -/
noncomputable def e181x2679 : Entry :=
  ⟨((-2215,-1130,1090),(-1390,535,-2270),(-730,2410,1015)),4,0,133⟩
/-- Rotation entry 2680 in the panel certificates modulo 181. -/
noncomputable def e181x2680 : Entry :=
  ⟨((-1225,2350,-590),(-2410,-1250,25),(250,-535,-2650)),4,0,145⟩
/-- Rotation entry 2681 in the panel certificates modulo 181. -/
noncomputable def e181x2681 : Entry :=
  ⟨((2270,1090,1015),(1390,-2215,-730),(-535,-1130,2410)),4,0,159⟩
/-- Rotation entry 2682 in the panel certificates modulo 181. -/
noncomputable def e181x2682 : Entry :=
  ⟨((-535,2410,-1130),(1390,-730,-2215),(2270,1015,1090)),4,0,168⟩
/-- Rotation entry 2683 in the panel certificates modulo 181. -/
noncomputable def e181x2683 : Entry :=
  ⟨((-2215,730,1390),(-1090,1015,-2270),(-1130,-2410,-535)),4,0,180⟩
/-- Rotation entry 2684 in the panel certificates modulo 181. -/
noncomputable def e181x2684 : Entry := ⟨((2520,-69,1008),(-960,-1008,2331),(-315,2520,960)),0,5,62⟩
/-- Rotation entry 2685 in the panel certificates modulo 181. -/
noncomputable def e181x2685 : Entry :=
  ⟨((-900,2013,1584),(-2475,-1116,12),(-660,1440,-2205)),0,5,87⟩
/-- Rotation entry 2686 in the panel certificates modulo 181. -/
noncomputable def e181x2686 : Entry :=
  ⟨((-1440,2205,-660),(1635,432,-2124),(1620,1524,1557)),0,5,100⟩
/-- Rotation entry 2687 in the panel certificates modulo 181. -/
noncomputable def e181x2687 : Entry :=
  ⟨((-2520,324,957),(-660,-2475,-900),(-765,1068,-2376)),0,5,119⟩
/-- Rotation entry 2688 in the panel certificates modulo 181. -/
noncomputable def e181x2688 : Entry := ⟨((-360,2580,765),(-2685,-396,72),(-180,747,-2604)),0,5,172⟩
/-- Rotation entry 2689 in the panel certificates modulo 181. -/
noncomputable def e181x2689 : Entry :=
  ⟨((-2280,765,-1260),(-315,-2520,-960),(-1440,-660,2205)),0,0,55⟩
/-- Rotation entry 2690 in the panel certificates modulo 181. -/
noncomputable def e181x2690 : Entry :=
  ⟨((1260,2205,-960),(2280,-1440,-315),(-765,-660,-2520)),0,0,89⟩
/-- Rotation entry 2691 in the panel certificates modulo 181. -/
noncomputable def e181x2691 : Entry := ⟨((455,1510,-2210),(1790,1495,1390),(-1990,1690,745)),4,0,15⟩
/-- Rotation entry 2692 in the panel certificates modulo 181. -/
noncomputable def e181x2692 : Entry := ⟨((-550,-215,2650),(-2425,1150,-410),(1090,2450,425)),4,0,19⟩
/-- Rotation entry 2693 in the panel certificates modulo 181. -/
noncomputable def e181x2693 : Entry :=
  ⟨((1255,290,2390),(1610,-2105,-590),(1790,1690,-1145)),4,0,47⟩
/-- Rotation entry 2694 in the panel certificates modulo 181. -/
noncomputable def e181x2694 : Entry := ⟨((-935,1430,-2110),(-2210,665,1430),(1270,2210,935)),4,0,60⟩
/-- Rotation entry 2695 in the panel certificates modulo 181. -/
noncomputable def e181x2695 : Entry :=
  ⟨((-2630,665,110),(-535,-1790,-1970),(-410,-1930,1865)),4,0,80⟩
/-- Rotation entry 2696 in the panel certificates modulo 181. -/
noncomputable def e181x2696 : Entry :=
  ⟨((-1510,1690,1495),(2210,745,1390),(-455,-1990,1790)),4,0,100⟩
/-- Rotation entry 2697 in the panel certificates modulo 181. -/
noncomputable def e181x2697 : Entry := ⟨((-2615,710,170),(-290,-430,-2665),(670,2585,-490)),4,0,117⟩
/-- Rotation entry 2698 in the panel certificates modulo 181. -/
noncomputable def e181x2698 : Entry := ⟨((-315,2688,-216),(2520,216,-987),(-960,-315,-2520)),0,5,71⟩
/-- Rotation entry 2699 in the panel certificates modulo 181. -/
noncomputable def e181x2699 : Entry :=
  ⟨((-360,1467,2256),(2160,-1200,1125),(1605,1944,-1008)),0,5,114⟩
/-- Rotation entry 2700 in the panel certificates modulo 181. -/
noncomputable def e181x2700 : Entry := ⟨((180,312,2691),(1365,-2340,180),(-2340,-1341,312)),0,5,153⟩
/-- Rotation entry 2701 in the panel certificates modulo 181. -/
noncomputable def e181x2701 : Entry := ⟨((-660,171,2628),(765,-2580,360),(-2520,-828,-579)),0,5,167⟩
/-- Rotation entry 2702 in the panel certificates modulo 181. -/
noncomputable def e181x2702 : Entry :=
  ⟨((-2685,-360,180),(180,-2160,-1635),(-360,1605,-2160)),0,0,51⟩
/-- Rotation entry 2703 in the panel certificates modulo 181. -/
noncomputable def e181x2703 : Entry :=
  ⟨((-2685,-360,-180),(360,-1605,-2160),(-180,2160,-1635)),0,0,52⟩
/-- Rotation entry 2704 in the panel certificates modulo 181. -/
noncomputable def e181x2704 : Entry :=
  ⟨((-765,660,-2520),(-2280,-1440,315),(-1260,2205,960)),0,0,66⟩
/-- Rotation entry 2705 in the panel certificates modulo 181. -/
noncomputable def e181x2705 : Entry :=
  ⟨((-2280,-1260,765),(-315,-960,-2520),(-1440,2205,-660)),0,0,100⟩
/-- Rotation entry 2706 in the panel certificates modulo 181. -/
noncomputable def e181x2706 : Entry :=
  ⟨((-675,1200,-2340),(-1500,-2160,-675),(-2160,1125,1200)),0,0,110⟩
/-- Rotation entry 2707 in the panel certificates modulo 181. -/
noncomputable def e181x2707 : Entry :=
  ⟨((-2040,-360,-1755),(-1620,-765,2040),(-765,2580,360)),0,0,166⟩
/-- Rotation entry 2708 in the panel certificates modulo 181. -/
noncomputable def e181x2708 : Entry :=
  ⟨((-1090,-425,2450),(550,-2650,-215),(-2425,-410,-1150)),3,0,15⟩
/-- Rotation entry 2709 in the panel certificates modulo 181. -/
noncomputable def e181x2709 : Entry := ⟨((-170,-490,2665),(710,-2585,-430),(2615,670,290)),3,0,18⟩
/-- Rotation entry 2710 in the panel certificates modulo 181. -/
noncomputable def e181x2710 : Entry :=
  ⟨((-1255,-290,2390),(1790,1690,1145),(-1610,2105,-590)),3,0,48⟩
/-- Rotation entry 2711 in the panel certificates modulo 181. -/
noncomputable def e181x2711 : Entry :=
  ⟨((-1145,2390,-590),(1690,290,-2105),(-1790,-1255,-1610)),3,0,60⟩
/-- Rotation entry 2712 in the panel certificates modulo 181. -/
noncomputable def e181x2712 : Entry :=
  ⟨((-2210,935,1270),(-1430,-2110,-935),(-665,1430,-2210)),3,0,82⟩
/-- Rotation entry 2713 in the panel certificates modulo 181. -/
noncomputable def e181x2713 : Entry :=
  ⟨((-2375,410,-1250),(950,-1250,-2215),(910,2375,-950)),3,0,87⟩
/-- Rotation entry 2714 in the panel certificates modulo 181. -/
noncomputable def e181x2714 : Entry := ⟨((-2615,-730,10),(430,-1510,2215),(-590,2135,1570)),3,0,89⟩
/-- Rotation entry 2715 in the panel certificates modulo 181. -/
noncomputable def e181x2715 : Entry :=
  ⟨((-215,2390,1270),(-1790,830,-1865),(2030,985,-1510)),3,0,103⟩
/-- Rotation entry 2716 in the panel certificates modulo 181. -/
noncomputable def e181x2716 : Entry := ⟨((170,-710,2615),(-2665,430,290),(490,2585,670)),3,0,133⟩
/-- Rotation entry 2717 in the panel certificates modulo 181. -/
noncomputable def e181x2717 : Entry := ⟨((985,770,2410),(10,2585,-830),(-2530,310,935)),3,0,145⟩
/-- Rotation entry 2718 in the panel certificates modulo 181. -/
noncomputable def e181x2718 : Entry :=
  ⟨((-2695,-110,-310),(110,2110,-1705),(-310,1705,2090)),3,0,159⟩
/-- Rotation entry 2719 in the panel certificates modulo 181. -/
noncomputable def e181x2719 : Entry := ⟨((1550,250,2215),(2090,775,-1550),(-775,2590,250)),4,0,48⟩
/-- Rotation entry 2720 in the panel certificates modulo 181. -/
noncomputable def e181x2720 : Entry := ⟨((-10,985,2530),(830,2410,-935),(-2585,770,-310)),4,0,62⟩
/-- Rotation entry 2721 in the panel certificates modulo 181. -/
noncomputable def e181x2721 : Entry :=
  ⟨((1270,215,2390),(1865,-1790,-830),(1510,2030,-985)),4,0,103⟩
/-- Rotation entry 2722 in the panel certificates modulo 181. -/
noncomputable def e181x2722 : Entry :=
  ⟨((-2215,1090,-1130),(-1390,-2270,535),(-730,1015,2410)),4,0,111⟩
/-- Rotation entry 2723 in the panel certificates modulo 181. -/
noncomputable def e181x2723 : Entry := ⟨((0,1629,2172),(285,2160,-1620),(2700,-228,171)),0,5,19⟩
/-- Rotation entry 2724 in the panel certificates modulo 181. -/
noncomputable def e181x2724 : Entry :=
  ⟨((-2580,828,-171),(-765,-2520,-660),(-360,-579,2628)),0,5,70⟩
/-- Rotation entry 2725 in the panel certificates modulo 181. -/
noncomputable def e181x2725 : Entry :=
  ⟨((-1605,1008,1944),(360,-2256,1467),(2160,1125,1200)),0,5,111⟩
/-- Rotation entry 2726 in the panel certificates modulo 181. -/
noncomputable def e181x2726 : Entry := ⟨((765,360,2580),(2520,579,-828),(660,-2628,171)),0,5,168⟩
/-- Rotation entry 2727 in the panel certificates modulo 181. -/
noncomputable def e181x2727 : Entry := ⟨((-2590,-470,665),(250,-2569,-842),(775,-742,2494)),3,5,117⟩
/-- Rotation entry 2728 in the panel certificates modulo 181. -/
noncomputable def e181x2728 : Entry :=
  ⟨((-2280,-765,1260),(315,-2520,-960),(1440,-660,2205)),0,0,62⟩
/-- Rotation entry 2729 in the panel certificates modulo 181. -/
noncomputable def e181x2729 : Entry := ⟨((-960,1260,-2205),(2520,765,-660),(-315,2280,1440)),0,0,95⟩
/-- Rotation entry 2730 in the panel certificates modulo 181. -/
noncomputable def e181x2730 : Entry := ⟨((1550,2215,250),(2090,-1550,775),(-775,250,2590)),4,0,51⟩
/-- Rotation entry 2731 in the panel certificates modulo 181. -/
noncomputable def e181x2731 : Entry :=
  ⟨((665,-470,2590),(1490,-2135,-770),(2170,1610,-265)),4,0,114⟩
/-- Rotation entry 2732 in the panel certificates modulo 181. -/
noncomputable def e181x2732 : Entry :=
  ⟨((-590,1145,2390),(2105,1690,-290),(1610,-1790,1255)),4,0,63⟩
/-- Rotation entry 2733 in the panel certificates modulo 181. -/
noncomputable def e181x2733 : Entry :=
  ⟨((-1570,10,2215),(-2135,-730,-1510),(-590,2615,-430)),4,0,150⟩
/-- Rotation entry 2734 in the panel certificates modulo 181. -/
noncomputable def e181x2734 : Entry :=
  ⟨((-535,-1130,2410),(1390,-2215,-730),(2270,1090,1015)),4,0,159⟩
/-- Rotation entry 2735 in the panel certificates modulo 181. -/
noncomputable def e181x2735 : Entry :=
  ⟨((-70,-1610,2185),(-1610,-1735,-1330),(-2185,1330,910)),4,0,172⟩
/-- Rotation entry 2736 in the panel certificates modulo 181. -/
noncomputable def e181x2736 : Entry :=
  ⟨((-2534,905,362),(-362,-1810,1991),(-905,-1810,-1810)),4,3,0⟩
/-- Rotation entry 2737 in the panel certificates modulo 181. -/
noncomputable def e181x2737 : Entry :=
  ⟨((-2160,795,1440),(-1620,-1440,-1635),(285,-2160,1620)),0,0,14⟩
/-- Rotation entry 2738 in the panel certificates modulo 181. -/
noncomputable def e181x2738 : Entry :=
  ⟨((1705,1810,-1090),(710,-1810,-1895),(1990,-905,1610)),2,0,10⟩
/-- Rotation entry 2739 in the panel certificates modulo 181. -/
noncomputable def e181x2739 : Entry := ⟨((1990,745,-1690),(1790,-1390,1495),(455,2210,1510)),2,0,19⟩
/-- Rotation entry 2740 in the panel certificates modulo 181. -/
noncomputable def e181x2740 : Entry :=
  ⟨((-1490,1015,2030),(-2030,490,-1735),(1015,2470,-490)),2,0,47⟩
/-- Rotation entry 2741 in the panel certificates modulo 181. -/
noncomputable def e181x2741 : Entry :=
  ⟨((-2090,775,1550),(-775,-2590,250),(-1550,250,-2215)),2,0,50⟩
/-- Rotation entry 2742 in the panel certificates modulo 181. -/
noncomputable def e181x2742 : Entry := ⟨((1790,1970,535),(665,110,-2630),(-1930,1865,-410)),2,0,62⟩
/-- Rotation entry 2743 in the panel certificates modulo 181. -/
noncomputable def e181x2743 : Entry := ⟨((430,2215,-1510),(-2615,10,-730),(590,-1570,-2135)),2,0,70⟩
/-- Rotation entry 2744 in the panel certificates modulo 181. -/
noncomputable def e181x2744 : Entry :=
  ⟨((-2210,1270,935),(-1430,-935,-2110),(-665,-2210,1430)),2,0,72⟩
/-- Rotation entry 2745 in the panel certificates modulo 181. -/
noncomputable def e181x2745 : Entry := ⟨((-1510,-430,2215),(2135,590,1570),(-730,2615,10)),2,0,73⟩
/-- Rotation entry 2746 in the panel certificates modulo 181. -/
noncomputable def e181x2746 : Entry :=
  ⟨((-1255,1610,-1790),(-290,-2105,-1690),(2390,590,-1145)),2,0,76⟩
/-- Rotation entry 2747 in the panel certificates modulo 181. -/
noncomputable def e181x2747 : Entry :=
  ⟨((-2215,1250,-950),(-950,-2375,-910),(-1250,-410,2375)),2,0,80⟩
/-- Rotation entry 2748 in the panel certificates modulo 181. -/
noncomputable def e181x2748 : Entry :=
  ⟨((1790,455,1990),(-1495,-1510,1690),(-1390,2210,745)),2,0,87⟩
/-- Rotation entry 2749 in the panel certificates modulo 181. -/
noncomputable def e181x2749 : Entry := ⟨((950,1250,2215),(2375,410,-1250),(910,-2375,950)),2,0,94⟩
/-- Rotation entry 2750 in the panel certificates modulo 181. -/
noncomputable def e181x2750 : Entry :=
  ⟨((-1865,1510,-1270),(-830,985,2390),(1790,2030,-215)),2,0,117⟩
/-- Rotation entry 2751 in the panel certificates modulo 181. -/
noncomputable def e181x2751 : Entry := ⟨((985,1510,2030),(830,1865,-1790),(-2390,1270,215)),2,0,122⟩
/-- Rotation entry 2752 in the panel certificates modulo 181. -/
noncomputable def e181x2752 : Entry :=
  ⟨((1015,2410,-730),(1090,-1130,-2215),(-2270,535,-1390)),2,0,123⟩
/-- Rotation entry 2753 in the panel certificates modulo 181. -/
noncomputable def e181x2753 : Entry := ⟨((2410,1225,-250),(1250,-2350,535),(-25,590,2650)),2,0,159⟩
/-- Rotation entry 2754 in the panel certificates modulo 181. -/
noncomputable def e181x2754 : Entry :=
  ⟨((-110,2110,-1705),(2695,-110,-310),(-310,-1705,-2090)),2,0,166⟩
/-- Rotation entry 2755 in the panel certificates modulo 181. -/
noncomputable def e181x2755 : Entry := ⟨((110,-310,2695),(1705,-2090,-310),(2110,1705,110)),2,0,180⟩
/-- Rotation entry 2756 in the panel certificates modulo 181. -/
noncomputable def e181x2756 : Entry :=
  ⟨((-1620,1635,-1440),(-1068,-2160,-1251),(-1899,-180,1932)),0,3,15⟩
/-- Rotation entry 2757 in the panel certificates modulo 181. -/
noncomputable def e181x2757 : Entry :=
  ⟨((144,2280,-1467),(795,-1440,-2160),(-2592,-315,-744)),0,3,23⟩
/-- Rotation entry 2758 in the panel certificates modulo 181. -/
noncomputable def e181x2758 : Entry :=
  ⟨((-2133,1500,-756),(444,-675,-2592),(-1620,-2160,285)),0,3,33⟩
/-- Rotation entry 2759 in the panel certificates modulo 181. -/
noncomputable def e181x2759 : Entry :=
  ⟨((1635,1440,1620),(2124,-660,-1557),(-432,2205,-1524)),0,3,40⟩
/-- Rotation entry 2760 in the panel certificates modulo 181. -/
noncomputable def e181x2760 : Entry := ⟨((-180,360,-2685),(2604,765,-72),(-747,2580,396)),0,3,44⟩
/-- Rotation entry 2761 in the panel certificates modulo 181. -/
noncomputable def e181x2761 : Entry :=
  ⟨((-2628,-555,-396),(96,1260,-2403),(-675,2340,1200)),0,3,107⟩
/-- Rotation entry 2762 in the panel certificates modulo 181. -/
noncomputable def e181x2762 : Entry :=
  ⟨((-938,1225,2234),(-730,-2410,1015),(-2441,250,-1162)),2,3,114⟩
/-- Rotation entry 2763 in the panel certificates modulo 181. -/
noncomputable def e181x2763 : Entry := ⟨((-2327,550,1286),(-586,-2650,73),(1270,-215,2390)),2,3,119⟩
/-- Rotation entry 2764 in the panel certificates modulo 181. -/
noncomputable def e181x2764 : Entry :=
  ⟨((-1858,1430,1369),(-1705,-2110,-110),(-1006,935,-2342)),2,3,172⟩
/-- Rotation entry 2765 in the panel certificates modulo 181. -/
noncomputable def e181x2765 : Entry := ⟨((1810,1991,-362),(-905,362,-2534),(1810,-1810,-905)),3,5,0⟩
/-- Rotation entry 2766 in the panel certificates modulo 181. -/
noncomputable def e181x2766 : Entry := ⟨((-765,2520,660),(2280,315,1440),(-1260,-960,2205)),0,0,63⟩
/-- Rotation entry 2767 in the panel certificates modulo 181. -/
noncomputable def e181x2767 : Entry :=
  ⟨((180,-1365,2340),(2340,1260,555),(-1365,1980,1260)),0,0,141⟩
/-- Rotation entry 2768 in the panel certificates modulo 181. -/
noncomputable def e181x2768 : Entry :=
  ⟨((-1895,1810,-710),(-1610,-905,1990),(-1090,-1810,-1705)),1,0,10⟩
/-- Rotation entry 2769 in the panel certificates modulo 181. -/
noncomputable def e181x2769 : Entry := ⟨((-2615,-290,670),(-710,430,-2585),(-170,2665,490)),1,0,19⟩
/-- Rotation entry 2770 in the panel certificates modulo 181. -/
noncomputable def e181x2770 : Entry := ⟨((470,2135,1610),(665,1490,-2170),(2590,-770,265)),1,0,33⟩
/-- Rotation entry 2771 in the panel certificates modulo 181. -/
noncomputable def e181x2771 : Entry :=
  ⟨((-1790,1930,-665),(535,-410,-2630),(-1970,-1865,-110)),1,0,47⟩
/-- Rotation entry 2772 in the panel certificates modulo 181. -/
noncomputable def e181x2772 : Entry :=
  ⟨((-905,1990,-1610),(1810,1705,1090),(-1810,710,1895)),1,0,54⟩
/-- Rotation entry 2773 in the panel certificates modulo 181. -/
noncomputable def e181x2773 : Entry := ⟨((2215,1510,430),(1570,-2135,-590),(-10,-730,2615)),1,0,60⟩
/-- Rotation entry 2774 in the panel certificates modulo 181. -/
noncomputable def e181x2774 : Entry :=
  ⟨((-2105,1690,-290),(-1610,-1790,1255),(-590,-1145,-2390)),1,0,70⟩
/-- Rotation entry 2775 in the panel certificates modulo 181. -/
noncomputable def e181x2775 : Entry :=
  ⟨((215,2450,-1150),(-550,-1090,-2425),(-2650,425,410)),1,0,76⟩
/-- Rotation entry 2776 in the panel certificates modulo 181. -/
noncomputable def e181x2776 : Entry :=
  ⟨((1690,1510,1495),(745,-2210,1390),(1990,-455,-1790)),1,0,80⟩
/-- Rotation entry 2777 in the panel certificates modulo 181. -/
noncomputable def e181x2777 : Entry :=
  ⟨((-2630,-665,-110),(410,-1930,1865),(-535,1790,1970)),1,0,85⟩
/-- Rotation entry 2778 in the panel certificates modulo 181. -/
noncomputable def e181x2778 : Entry :=
  ⟨((-1865,1930,-410),(-110,-665,-2630),(-1970,-1790,535)),1,0,87⟩
/-- Rotation entry 2779 in the panel certificates modulo 181. -/
noncomputable def e181x2779 : Entry :=
  ⟨((-2270,535,1390),(1090,-1130,2215),(1015,2410,730)),1,0,117⟩
/-- Rotation entry 2780 in the panel certificates modulo 181. -/
noncomputable def e181x2780 : Entry := ⟨((1270,1510,-1865),(2390,-985,830),(215,2030,1790)),1,0,133⟩
/-- Rotation entry 2781 in the panel certificates modulo 181. -/
noncomputable def e181x2781 : Entry :=
  ⟨((-2185,1610,-70),(-1330,-1735,1610),(-910,-1330,-2185)),1,0,159⟩
/-- Rotation entry 2782 in the panel certificates modulo 181. -/
noncomputable def e181x2782 : Entry :=
  ⟨((-110,2110,1705),(-2695,110,-310),(-310,-1705,2090)),1,0,167⟩
/-- Rotation entry 2783 in the panel certificates modulo 181. -/
noncomputable def e181x2783 : Entry := ⟨((535,2350,-1250),(2650,-590,25),(250,1225,2410)),1,0,172⟩
/-- Rotation entry 2784 in the panel certificates modulo 181. -/
noncomputable def e181x2784 : Entry := ⟨((1225,250,2410),(590,-2650,-25),(-2350,-535,1250)),1,0,180⟩
/-- Rotation entry 2785 in the panel certificates modulo 181. -/
noncomputable def e181x2785 : Entry := ⟨((2170,1490,-665),(1610,-2135,470),(265,770,2590)),3,0,19⟩
/-- Rotation entry 2786 in the panel certificates modulo 181. -/
noncomputable def e181x2786 : Entry :=
  ⟨((-670,-290,2615),(490,-2665,-170),(-2585,-430,-710)),3,0,33⟩
/-- Rotation entry 2787 in the panel certificates modulo 181. -/
noncomputable def e181x2787 : Entry :=
  ⟨((2185,1610,70),(1330,-1735,-1610),(-910,1330,-2185)),3,0,167⟩
/-- Rotation entry 2788 in the panel certificates modulo 181. -/
noncomputable def e181x2788 : Entry := ⟨((-2604,765,-72),(180,360,-2685),(-747,-2580,-396)),0,2,29⟩
/-- Rotation entry 2789 in the panel certificates modulo 181. -/
noncomputable def e181x2789 : Entry := ⟨((1635,2160,180),(1836,-1500,1323),(-1152,675,2364)),0,2,44⟩
/-- Rotation entry 2790 in the panel certificates modulo 181. -/
noncomputable def e181x2790 : Entry :=
  ⟨((360,2160,1605),(1467,1200,-1944),(-2256,1125,-1008)),0,2,47⟩
/-- Rotation entry 2791 in the panel certificates modulo 181. -/
noncomputable def e181x2791 : Entry := ⟨((0,285,2700),(2172,-1620,171),(-1629,-2160,228)),0,2,53⟩
/-- Rotation entry 2792 in the panel certificates modulo 181. -/
noncomputable def e181x2792 : Entry :=
  ⟨((-2280,-765,1260),(-612,-1620,-2091),(-1341,2040,-1188)),0,2,62⟩
/-- Rotation entry 2793 in the panel certificates modulo 181. -/
noncomputable def e181x2793 : Entry := ⟨((1851,1440,1368),(1440,315,-2280),(1368,-2280,549)),0,2,72⟩
/-- Rotation entry 2794 in the panel certificates modulo 181. -/
noncomputable def e181x2794 : Entry :=
  ⟨((-2628,555,396),(-675,-2340,-1200),(-96,1260,-2403)),0,2,114⟩
/-- Rotation entry 2795 in the panel certificates modulo 181. -/
noncomputable def e181x2795 : Entry := ⟨((396,-555,2628),(-2403,-1260,96),(-1200,2340,675)),0,2,117⟩
/-- Rotation entry 2796 in the panel certificates modulo 181. -/
noncomputable def e181x2796 : Entry := ⟨((2376,765,1068),(900,660,-2475),(-957,2520,324)),0,2,119⟩
/-- Rotation entry 2797 in the panel certificates modulo 181. -/
noncomputable def e181x2797 : Entry := ⟨((-2700,171,228),(0,2172,-1629),(285,1620,2160)),0,5,18⟩
/-- Rotation entry 2798 in the panel certificates modulo 181. -/
noncomputable def e181x2798 : Entry :=
  ⟨((-1635,2160,180),(-1440,-1251,1932),(-1620,-1068,-1899)),0,5,29⟩
/-- Rotation entry 2799 in the panel certificates modulo 181. -/
noncomputable def e181x2799 : Entry :=
  ⟨((310,2222,-1529),(-2090,-775,-1550),(1705,-1354,-1622)),3,5,47⟩
/-- Rotation entry 2800 in the panel certificates modulo 181. -/
noncomputable def e181x2800 : Entry := ⟨((180,360,2685),(-2160,-1605,360),(-1635,2160,-180)),0,0,30⟩
/-- Rotation entry 2801 in the panel certificates modulo 181. -/
noncomputable def e181x2801 : Entry :=
  ⟨((-2685,180,-360),(180,-1635,-2160),(-360,-2160,1605)),0,0,48⟩
/-- Rotation entry 2802 in the panel certificates modulo 181. -/
noncomputable def e181x2802 : Entry :=
  ⟨((-960,315,-2520),(-2205,-1440,660),(-1260,2280,765)),0,0,80⟩
/-- Rotation entry 2803 in the panel certificates modulo 181. -/
noncomputable def e181x2803 : Entry :=
  ⟨((-590,2105,-1610),(-1145,-1690,-1790),(-2390,290,1255)),3,0,8⟩
/-- Rotation entry 2804 in the panel certificates modulo 181. -/
noncomputable def e181x2804 : Entry := ⟨((1250,2410,-25),(-535,250,-2650),(-2350,1225,590)),3,0,138⟩
/-- Rotation entry 2805 in the panel certificates modulo 181. -/
noncomputable def e181x2805 : Entry := ⟨((-2650,535,-250),(-590,-2350,1225),(25,1250,2410)),3,0,153⟩
/-- Rotation entry 2806 in the panel certificates modulo 181. -/
noncomputable def e181x2806 : Entry := ⟨((-2592,675,444),(-285,-2160,1620),(756,1500,2133)),0,2,19⟩
/-- Rotation entry 2807 in the panel certificates modulo 181. -/
noncomputable def e181x2807 : Entry :=
  ⟨((2283,1260,-756),(-1260,960,-2205),(-756,2205,1392)),0,2,70⟩
/-- Rotation entry 2808 in the panel certificates modulo 181. -/
noncomputable def e181x2808 : Entry :=
  ⟨((1836,1635,-1152),(-1323,-180,-2364),(-1500,2160,675)),0,2,111⟩
/-- Rotation entry 2809 in the panel certificates modulo 181. -/
noncomputable def e181x2809 : Entry :=
  ⟨((837,2160,1416),(1584,-1605,1512),(2040,360,-1755)),0,2,167⟩
/-- Rotation entry 2810 in the panel certificates modulo 181. -/
noncomputable def e181x2810 : Entry :=
  ⟨((-1173,1620,1836),(1836,-765,1848),(1620,2040,-765)),0,2,168⟩
/-- Rotation entry 2811 in the panel certificates modulo 181. -/
noncomputable def e181x2811 : Entry :=
  ⟨((-1260,-1365,1980),(555,-2340,-1260),(2340,-180,1365)),0,0,138⟩
/-- Rotation entry 2812 in the panel certificates modulo 181. -/
noncomputable def e181x2812 : Entry :=
  ⟨((-1365,-1260,1980),(180,-2340,-1365),(2340,-555,1260)),0,0,145⟩
/-- Rotation entry 2813 in the panel certificates modulo 181. -/
noncomputable def e181x2813 : Entry :=
  ⟨((-1365,-1980,1260),(-2340,1260,-555),(180,1365,2340)),0,0,150⟩
/-- Rotation entry 2814 in the panel certificates modulo 181. -/
noncomputable def e181x2814 : Entry :=
  ⟨((2040,1620,765),(1755,-2040,-360),(-360,-765,2580)),0,0,173⟩
/-- Rotation entry 2815 in the panel certificates modulo 181. -/
noncomputable def e181x2815 : Entry :=
  ⟨((1790,1390,1495),(455,-2210,1510),(1990,-745,-1690)),4,0,13⟩
/-- Rotation entry 2816 in the panel certificates modulo 181. -/
noncomputable def e181x2816 : Entry := ⟨((360,936,2523),(2040,-1755,360),(-1755,-1848,936)),0,5,162⟩
/-- Rotation entry 2817 in the panel certificates modulo 181. -/
noncomputable def e181x2817 : Entry :=
  ⟨((675,2340,1200),(-2160,1200,-1125),(-1500,-675,2160)),0,0,114⟩
/-- Rotation entry 2818 in the panel certificates modulo 181. -/
noncomputable def e181x2818 : Entry :=
  ⟨((-2340,1260,-555),(-1365,-1980,1260),(-180,-1365,-2340)),0,0,150⟩
/-- Rotation entry 2819 in the panel certificates modulo 181. -/
noncomputable def e181x2819 : Entry :=
  ⟨((-2685,-180,-360),(360,-2160,-1605),(-180,-1635,2160)),0,0,50⟩
/-- Rotation entry 2820 in the panel certificates modulo 181. -/
noncomputable def e181x2820 : Entry :=
  ⟨((675,-1500,2160),(1200,2160,1125),(-2340,675,1200)),0,0,108⟩
/-- Rotation entry 2821 in the panel certificates modulo 181. -/
noncomputable def e181x2821 : Entry := ⟨((2160,-795,1440),(1125,2448,-336),(-1200,864,2277)),0,5,13⟩
/-- Rotation entry 2822 in the panel certificates modulo 181. -/
noncomputable def e181x2822 : Entry := ⟨((-2160,-1605,360),(180,360,2685),(-1635,2160,-180)),0,0,30⟩
/-- Rotation entry 2823 in the panel certificates modulo 181. -/
noncomputable def e181x2823 : Entry :=
  ⟨((-830,-1321,2222),(1865,-1922,-446),(-1790,-1390,-1495)),4,5,13⟩
/-- Rotation entry 2824 in the panel certificates modulo 181. -/
noncomputable def e181x2824 : Entry := ⟨((-2172,0,1629),(-1629,0,-2172),(0,-2715,0)),0,2,0⟩
/-- Rotation entry 2825 in the panel certificates modulo 181. -/
noncomputable def e181x2825 : Entry :=
  ⟨((-1620,285,2160),(-1440,-2160,-795),(1635,-1620,1440)),0,0,32⟩
/-- Rotation entry 2826 in the panel certificates modulo 181. -/
noncomputable def e181x2826 : Entry :=
  ⟨((-1620,2160,285),(-1440,-795,-2160),(1635,1440,-1620)),0,0,39⟩
/-- Rotation entry 2827 in the panel certificates modulo 181. -/
noncomputable def e181x2827 : Entry := ⟨((-960,315,2520),(2205,1440,660),(1260,-2280,765)),0,0,78⟩
/-- Rotation entry 2828 in the panel certificates modulo 181. -/
noncomputable def e181x2828 : Entry :=
  ⟨((675,1200,2340),(-2160,-1125,1200),(-1500,2160,-675)),0,0,129⟩
/-- Rotation entry 2829 in the panel certificates modulo 181. -/
noncomputable def e181x2829 : Entry :=
  ⟨((-1260,1980,-1365),(555,-1260,-2340),(2340,1365,-180)),0,0,155⟩
/-- Rotation entry 2830 in the panel certificates modulo 181. -/
noncomputable def e181x2830 : Entry :=
  ⟨((-2030,1490,1015),(-1735,-2030,-490),(490,-1015,2470)),3,0,4⟩
/-- Rotation entry 2831 in the panel certificates modulo 181. -/
noncomputable def e181x2831 : Entry := ⟨((170,2665,-490),(-710,-430,-2585),(-2615,290,670)),3,0,13⟩
/-- Rotation entry 2832 in the panel certificates modulo 181. -/
noncomputable def e181x2832 : Entry := ⟨((-290,2615,670),(2665,170,490),(430,710,-2585)),3,0,22⟩
/-- Rotation entry 2833 in the panel certificates modulo 181. -/
noncomputable def e181x2833 : Entry :=
  ⟨((-2585,-430,-710),(490,-2665,-170),(-670,-290,2615)),3,0,33⟩
/-- Rotation entry 2834 in the panel certificates modulo 181. -/
noncomputable def e181x2834 : Entry := ⟨((-2650,-410,425),(215,1150,2450),(-550,2425,-1090)),3,0,72⟩
/-- Rotation entry 2835 in the panel certificates modulo 181. -/
noncomputable def e181x2835 : Entry :=
  ⟨((665,2470,-910),(2470,-910,-665),(-910,-665,-2470)),3,0,120⟩
/-- Rotation entry 2836 in the panel certificates modulo 181. -/
noncomputable def e181x2836 : Entry :=
  ⟨((-730,1510,2135),(-2615,-430,-590),(10,-2215,1570)),3,0,139⟩
/-- Rotation entry 2837 in the panel certificates modulo 181. -/
noncomputable def e181x2837 : Entry := ⟨((1510,2135,730),(2215,-1570,10),(-430,-590,2615)),3,0,157⟩
/-- Rotation entry 2838 in the panel certificates modulo 181. -/
noncomputable def e181x2838 : Entry :=
  ⟨((-2650,25,590),(-535,-1250,-2350),(-250,2410,-1225)),3,0,173⟩
/-- Rotation entry 2839 in the panel certificates modulo 181. -/
noncomputable def e181x2839 : Entry :=
  ⟨((-590,1610,2105),(1145,-1790,1690),(-2390,-1255,290)),4,0,4⟩
/-- Rotation entry 2840 in the panel certificates modulo 181. -/
noncomputable def e181x2840 : Entry :=
  ⟨((710,1810,-1895),(-1990,-905,-1610),(-1705,1810,1090)),4,0,10⟩
/-- Rotation entry 2841 in the panel certificates modulo 181. -/
noncomputable def e181x2841 : Entry :=
  ⟨((-425,2450,-1090),(-410,-1150,-2425),(2650,215,-550)),4,0,33⟩
/-- Rotation entry 2842 in the panel certificates modulo 181. -/
noncomputable def e181x2842 : Entry :=
  ⟨((1270,2390,215),(1865,-830,-1790),(1510,-985,2030)),4,0,120⟩
/-- Rotation entry 2843 in the panel certificates modulo 181. -/
noncomputable def e181x2843 : Entry := ⟨((770,985,2410),(-310,2530,-935),(-2585,-10,830)),4,0,138⟩
/-- Rotation entry 2844 in the panel certificates modulo 181. -/
noncomputable def e181x2844 : Entry := ⟨((590,2350,1225),(2650,-535,-250),(-25,-1250,2410)),4,0,139⟩
/-- Rotation entry 2845 in the panel certificates modulo 181. -/
noncomputable def e181x2845 : Entry :=
  ⟨((905,1810,1810),(1990,710,-1705),(-1610,1895,-1090)),4,0,157⟩
/-- Rotation entry 2846 in the panel certificates modulo 181. -/
noncomputable def e181x2846 : Entry :=
  ⟨((-2410,535,-1130),(-1015,-2270,1090),(-730,1390,2215)),4,0,173⟩
/-- Rotation entry 2847 in the panel certificates modulo 181. -/
noncomputable def e181x2847 : Entry :=
  ⟨((-2410,-1130,535),(-1015,1090,-2270),(-730,2215,1390)),4,0,175⟩
/-- Rotation entry 2848 in the panel certificates modulo 181. -/
noncomputable def e181x2848 : Entry := ⟨((-2580,747,396),(-765,-2604,-72),(360,-180,2685)),0,5,8⟩
/-- Rotation entry 2849 in the panel certificates modulo 181. -/
noncomputable def e181x2849 : Entry :=
  ⟨((1125,2448,-336),(2160,-795,1440),(1200,-864,-2277)),0,5,13⟩
/-- Rotation entry 2850 in the panel certificates modulo 181. -/
noncomputable def e181x2850 : Entry :=
  ⟨((-660,-1557,2124),(-1440,-1620,-1635),(-2205,1524,432)),0,5,22⟩
/-- Rotation entry 2851 in the panel certificates modulo 181. -/
noncomputable def e181x2851 : Entry :=
  ⟨((-1620,1068,1899),(1440,-1251,1932),(-1635,-2160,-180)),0,5,44⟩
/-- Rotation entry 2852 in the panel certificates modulo 181. -/
noncomputable def e181x2852 : Entry :=
  ⟨((-660,2475,-900),(1440,1116,2013),(-2205,-12,1584)),0,5,103⟩
/-- Rotation entry 2853 in the panel certificates modulo 181. -/
noncomputable def e181x2853 : Entry :=
  ⟨((-2090,-775,-1550),(310,2222,-1529),(-1705,1354,1622)),3,5,47⟩
/-- Rotation entry 2854 in the panel certificates modulo 181. -/
noncomputable def e181x2854 : Entry :=
  ⟨((-985,-2018,1526),(-2410,250,-1225),(-770,1799,1882)),3,5,168⟩
/-- Rotation entry 2855 in the panel certificates modulo 181. -/
noncomputable def e181x2855 : Entry := ⟨((2185,1526,518),(70,782,-2599),(-1610,2105,590)),4,5,47⟩
/-- Rotation entry 2856 in the panel certificates modulo 181. -/
noncomputable def e181x2856 : Entry := ⟨((-985,10,2530),(-2390,887,-934),(830,2566,313)),4,5,87⟩
/-- Rotation entry 2857 in the panel certificates modulo 181. -/
noncomputable def e181x2857 : Entry := ⟨((2534,362,-905),(-905,1810,-1810),(362,1991,1810)),2,1,0⟩
/-- Rotation entry 2858 in the panel certificates modulo 181. -/
noncomputable def e181x2858 : Entry := ⟨((1991,-362,-1810),(-362,2534,-905),(1810,905,1810)),3,1,0⟩
/-- Rotation entry 2859 in the panel certificates modulo 181. -/
noncomputable def e181x2859 : Entry := ⟨((2534,-905,362),(905,1810,-1810),(362,1810,1991)),3,2,0⟩
/-- Rotation entry 2860 in the panel certificates modulo 181. -/
noncomputable def e181x2860 : Entry :=
  ⟨((-1440,-2205,-660),(-2280,1260,765),(315,-960,2520)),0,0,59⟩
/-- Rotation entry 2861 in the panel certificates modulo 181. -/
noncomputable def e181x2861 : Entry :=
  ⟨((2280,-1440,315),(765,660,-2520),(-1260,-2205,-960)),0,0,67⟩
/-- Rotation entry 2862 in the panel certificates modulo 181. -/
noncomputable def e181x2862 : Entry :=
  ⟨((660,-2520,765),(-2205,-960,-1260),(1440,-315,-2280)),0,0,79⟩
/-- Rotation entry 2863 in the panel certificates modulo 181. -/
noncomputable def e181x2863 : Entry :=
  ⟨((-765,-2520,660),(-2280,315,-1440),(-1260,960,2205)),0,0,88⟩
/-- Rotation entry 2864 in the panel certificates modulo 181. -/
noncomputable def e181x2864 : Entry := ⟨((660,900,2475),(-2475,-660,900),(900,-2475,660)),0,0,104⟩
/-- Rotation entry 2865 in the panel certificates modulo 181. -/
noncomputable def e181x2865 : Entry :=
  ⟨((-1200,-2340,675),(-2160,675,-1500),(1125,-1200,-2160)),0,0,126⟩
/-- Rotation entry 2866 in the panel certificates modulo 181. -/
noncomputable def e181x2866 : Entry :=
  ⟨((-675,-2340,1200),(-1500,-675,-2160),(-2160,1200,1125)),0,0,128⟩
/-- Rotation entry 2867 in the panel certificates modulo 181. -/
noncomputable def e181x2867 : Entry :=
  ⟨((1260,-1365,1980),(-2340,-180,1365),(-555,-2340,-1260)),0,0,135⟩
/-- Rotation entry 2868 in the panel certificates modulo 181. -/
noncomputable def e181x2868 : Entry :=
  ⟨((1620,-765,2040),(2040,-360,-1755),(-765,-2580,-360)),0,0,159⟩
/-- Rotation entry 2869 in the panel certificates modulo 181. -/
noncomputable def e181x2869 : Entry :=
  ⟨((2580,765,-360),(-765,1620,-2040),(360,-2040,-1755)),0,0,165⟩
/-- Rotation entry 2870 in the panel certificates modulo 181. -/
noncomputable def e181x2870 : Entry :=
  ⟨((-1145,-1790,-1690),(-590,-1610,2105),(2390,-1255,-290)),2,0,6⟩
/-- Rotation entry 2871 in the panel certificates modulo 181. -/
noncomputable def e181x2871 : Entry :=
  ⟨((-1970,-1865,110),(-535,410,-2630),(1790,-1930,-665)),2,0,48⟩
/-- Rotation entry 2872 in the panel certificates modulo 181. -/
noncomputable def e181x2872 : Entry :=
  ⟨((935,-1270,-2210),(-2110,935,-1430),(-1430,-2210,665)),2,0,93⟩
/-- Rotation entry 2873 in the panel certificates modulo 181. -/
noncomputable def e181x2873 : Entry :=
  ⟨((-1015,-730,2410),(-1090,-2215,-1130),(2270,-1390,535)),2,0,115⟩
/-- Rotation entry 2874 in the panel certificates modulo 181. -/
noncomputable def e181x2874 : Entry :=
  ⟨((1250,-535,2350),(-2410,-250,1225),(-25,-2650,-590)),2,0,169⟩
/-- Rotation entry 2875 in the panel certificates modulo 181. -/
noncomputable def e181x2875 : Entry :=
  ⟨((1620,1440,1635),(-1557,-660,2124),(1524,-2205,432)),0,2,14⟩
/-- Rotation entry 2876 in the panel certificates modulo 181. -/
noncomputable def e181x2876 : Entry :=
  ⟨((1251,-2160,1068),(1440,1635,1620),(-1932,-180,1899)),0,2,25⟩
/-- Rotation entry 2877 in the panel certificates modulo 181. -/
noncomputable def e181x2877 : Entry :=
  ⟨((837,-2040,-1584),(1416,1755,-1512),(-2160,360,-1605)),0,2,37⟩
/-- Rotation entry 2878 in the panel certificates modulo 181. -/
noncomputable def e181x2878 : Entry :=
  ⟨((432,-2205,-1524),(1635,1440,-1620),(-2124,660,-1557)),0,2,39⟩
/-- Rotation entry 2879 in the panel certificates modulo 181. -/
noncomputable def e181x2879 : Entry := ⟨((2172,0,-1629),(-171,2700,-228),(-1620,-285,-2160)),0,2,41⟩
/-- Rotation entry 2880 in the panel certificates modulo 181. -/
noncomputable def e181x2880 : Entry :=
  ⟨((315,-1440,-2280),(-2592,-795,144),(744,-2160,1467)),0,2,60⟩
/-- Rotation entry 2881 in the panel certificates modulo 181. -/
noncomputable def e181x2881 : Entry :=
  ⟨((2283,1260,-756),(-1260,960,-2205),(756,-2205,-1392)),0,2,70⟩
/-- Rotation entry 2882 in the panel certificates modulo 181. -/
noncomputable def e181x2882 : Entry :=
  ⟨((2091,-1620,-612),(1188,2040,-1341),(-1260,-765,-2280)),0,2,75⟩
/-- Rotation entry 2883 in the panel certificates modulo 181. -/
noncomputable def e181x2883 : Entry :=
  ⟨((-963,-2340,-984),(-1116,-555,2412),(2280,-1260,765)),0,2,97⟩
/-- Rotation entry 2884 in the panel certificates modulo 181. -/
noncomputable def e181x2884 : Entry :=
  ⟨((-675,-2340,-1200),(-2628,555,396),(96,-1260,2403)),0,2,114⟩
/-- Rotation entry 2885 in the panel certificates modulo 181. -/
noncomputable def e181x2885 : Entry := ⟨((2475,-660,-900),(12,2205,-1584),(1116,1440,2013)),0,2,121⟩
/-- Rotation entry 2886 in the panel certificates modulo 181. -/
noncomputable def e181x2886 : Entry :=
  ⟨((-180,-2340,-1365),(1053,1200,-2196),(2496,-675,828)),0,2,140⟩
/-- Rotation entry 2887 in the panel certificates modulo 181. -/
noncomputable def e181x2887 : Entry := ⟨((1260,-2340,555),(-2403,-1200,396),(96,675,2628)),0,2,143⟩
/-- Rotation entry 2888 in the panel certificates modulo 181. -/
noncomputable def e181x2888 : Entry := ⟨((2523,360,-936),(360,2040,1755),(-936,1755,-1848)),0,2,160⟩
/-- Rotation entry 2889 in the panel certificates modulo 181. -/
noncomputable def e181x2889 : Entry :=
  ⟨((1584,-1605,1512),(837,2160,1416),(-2040,-360,1755)),0,2,167⟩
/-- Rotation entry 2890 in the panel certificates modulo 181. -/
noncomputable def e181x2890 : Entry :=
  ⟨((1755,360,2040),(-1416,2160,837),(1512,1605,-1584)),0,2,174⟩
/-- Rotation entry 2891 in the panel certificates modulo 181. -/
noncomputable def e181x2891 : Entry := ⟨((-396,-2685,72),(-2580,360,-765),(-747,180,2604)),0,2,180⟩
/-- Rotation entry 2892 in the panel certificates modulo 181. -/
noncomputable def e181x2892 : Entry :=
  ⟨((2523,-360,-936),(-936,-1755,-1848),(-360,2040,-1755)),0,2,182⟩
/-- Rotation entry 2893 in the panel certificates modulo 181. -/
noncomputable def e181x2893 : Entry := ⟨((1991,-1810,-362),(-362,-905,2534),(1810,1810,905)),2,2,0⟩
/-- Rotation entry 2894 in the panel certificates modulo 181. -/
noncomputable def e181x2894 : Entry := ⟨((1635,-2160,-180),(-180,-360,2685),(2160,1605,360)),0,0,29⟩
/-- Rotation entry 2895 in the panel certificates modulo 181. -/
noncomputable def e181x2895 : Entry :=
  ⟨((1635,-180,-2160),(-2160,-360,-1605),(180,-2685,360)),0,0,35⟩
/-- Rotation entry 2896 in the panel certificates modulo 181. -/
noncomputable def e181x2896 : Entry :=
  ⟨((1440,-2160,-795),(1620,285,2160),(1635,1620,-1440)),0,0,41⟩
/-- Rotation entry 2897 in the panel certificates modulo 181. -/
noncomputable def e181x2897 : Entry := ⟨((1440,-2205,-660),(2280,1260,765),(-315,-960,2520)),0,0,58⟩
/-- Rotation entry 2898 in the panel certificates modulo 181. -/
noncomputable def e181x2898 : Entry :=
  ⟨((-1260,-960,2205),(-2280,-315,-1440),(765,-2520,-660)),0,0,63⟩
/-- Rotation entry 2899 in the panel certificates modulo 181. -/
noncomputable def e181x2899 : Entry :=
  ⟨((-2280,-1440,315),(-765,660,-2520),(1260,-2205,-960)),0,0,66⟩
/-- Rotation entry 2900 in the panel certificates modulo 181. -/
noncomputable def e181x2900 : Entry :=
  ⟨((1260,-960,2205),(2280,-315,-1440),(-765,-2520,-660)),0,0,70⟩
/-- Rotation entry 2901 in the panel certificates modulo 181. -/
noncomputable def e181x2901 : Entry := ⟨((960,-2520,315),(2205,660,-1440),(1260,765,2280)),0,0,75⟩
/-- Rotation entry 2902 in the panel certificates modulo 181. -/
noncomputable def e181x2902 : Entry :=
  ⟨((-2205,-1440,660),(-960,315,-2520),(1260,-2280,-765)),0,0,80⟩
/-- Rotation entry 2903 in the panel certificates modulo 181. -/
noncomputable def e181x2903 : Entry :=
  ⟨((2205,-1440,660),(960,315,-2520),(-1260,-2280,-765)),0,0,85⟩
/-- Rotation entry 2904 in the panel certificates modulo 181. -/
noncomputable def e181x2904 : Entry := ⟨((765,-2520,660),(2280,315,-1440),(1260,960,2205)),0,0,93⟩
/-- Rotation entry 2905 in the panel certificates modulo 181. -/
noncomputable def e181x2905 : Entry := ⟨((-2475,-660,900),(660,900,2475),(900,-2475,660)),0,0,104⟩
/-- Rotation entry 2906 in the panel certificates modulo 181. -/
noncomputable def e181x2906 : Entry :=
  ⟨((1200,-2340,675),(2160,675,-1500),(-1125,-1200,-2160)),0,0,123⟩
/-- Rotation entry 2907 in the panel certificates modulo 181. -/
noncomputable def e181x2907 : Entry :=
  ⟨((-1260,-1365,1980),(2340,-180,1365),(555,-2340,-1260)),0,0,138⟩
/-- Rotation entry 2908 in the panel certificates modulo 181. -/
noncomputable def e181x2908 : Entry :=
  ⟨((-1620,-765,2040),(-2040,-360,-1755),(765,-2580,-360)),0,0,166⟩
/-- Rotation entry 2909 in the panel certificates modulo 181. -/
noncomputable def e181x2909 : Entry :=
  ⟨((-1610,-2135,470),(-2170,1490,-665),(265,-770,-2590)),2,0,14⟩
/-- Rotation entry 2910 in the panel certificates modulo 181. -/
noncomputable def e181x2910 : Entry :=
  ⟨((1790,-1390,1495),(1990,745,-1690),(-455,-2210,-1510)),2,0,19⟩
/-- Rotation entry 2911 in the panel certificates modulo 181. -/
noncomputable def e181x2911 : Entry := ⟨((2665,-170,-490),(290,2615,670),(430,-710,2585)),2,0,27⟩
/-- Rotation entry 2912 in the panel certificates modulo 181. -/
noncomputable def e181x2912 : Entry :=
  ⟨((-425,-2450,-1090),(2650,-215,-550),(410,-1150,2425)),2,0,39⟩
/-- Rotation entry 2913 in the panel certificates modulo 181. -/
noncomputable def e181x2913 : Entry :=
  ⟨((1510,-455,2210),(-1495,1790,1390),(-1690,-1990,745)),2,0,42⟩
/-- Rotation entry 2914 in the panel certificates modulo 181. -/
noncomputable def e181x2914 : Entry :=
  ⟨((-290,-2105,-1690),(-1255,1610,-1790),(-2390,-590,1145)),2,0,76⟩
/-- Rotation entry 2915 in the panel certificates modulo 181. -/
noncomputable def e181x2915 : Entry :=
  ⟨((-590,-2135,-1570),(-2615,730,-10),(430,1510,-2215)),2,0,92⟩
/-- Rotation entry 2916 in the panel certificates modulo 181. -/
noncomputable def e181x2916 : Entry :=
  ⟨((1690,-2105,290),(-1145,-590,2390),(1790,1610,1255)),2,0,95⟩
/-- Rotation entry 2917 in the panel certificates modulo 181. -/
noncomputable def e181x2917 : Entry :=
  ⟨((2170,-1610,-265),(1490,2135,-770),(-665,-470,-2590)),2,0,133⟩
/-- Rotation entry 2918 in the panel certificates modulo 181. -/
noncomputable def e181x2918 : Entry :=
  ⟨((-590,-2615,-430),(-1570,-10,2215),(2135,-730,1510)),2,0,141⟩
/-- Rotation entry 2919 in the panel certificates modulo 181. -/
noncomputable def e181x2919 : Entry :=
  ⟨((-1225,-2350,-590),(-2410,1250,25),(-250,-535,2650)),2,0,154⟩
/-- Rotation entry 2920 in the panel certificates modulo 181. -/
noncomputable def e181x2920 : Entry :=
  ⟨((2185,70,1610),(1330,-1610,-1735),(-910,-2185,1330)),2,0,162⟩
/-- Rotation entry 2921 in the panel certificates modulo 181. -/
noncomputable def e181x2921 : Entry :=
  ⟨((-1330,-910,2185),(-1735,-1330,-1610),(1610,-2185,70)),2,0,165⟩
/-- Rotation entry 2922 in the panel certificates modulo 181. -/
noncomputable def e181x2922 : Entry :=
  ⟨((2090,-310,1705),(-1705,110,2110),(-310,-2695,-110)),2,0,171⟩
/-- Rotation entry 2923 in the panel certificates modulo 181. -/
noncomputable def e181x2923 : Entry :=
  ⟨((-2185,-1330,910),(-1610,1735,-1330),(70,-1610,-2185)),2,0,174⟩
/-- Rotation entry 2924 in the panel certificates modulo 181. -/
noncomputable def e181x2924 : Entry := ⟨((1629,0,2172),(-2160,285,1620),(-228,-2700,171)),0,2,22⟩
/-- Rotation entry 2925 in the panel certificates modulo 181. -/
noncomputable def e181x2925 : Entry :=
  ⟨((1851,-1440,1368),(1368,2280,549),(1440,-315,-2280)),0,2,79⟩
/-- Rotation entry 2926 in the panel certificates modulo 181. -/
noncomputable def e181x2926 : Entry :=
  ⟨((675,-2160,-1500),(-2592,-285,-756),(-444,-1620,2133)),0,2,109⟩
/-- Rotation entry 2927 in the panel certificates modulo 181. -/
noncomputable def e181x2927 : Entry := ⟨((-900,-660,2475),(2376,765,1068),(957,-2520,-324)),0,2,119⟩
/-- Rotation entry 2928 in the panel certificates modulo 181. -/
noncomputable def e181x2928 : Entry :=
  ⟨((2013,-1440,-1116),(-900,660,-2475),(1584,2205,12)),0,2,122⟩
/-- Rotation entry 2929 in the panel certificates modulo 181. -/
noncomputable def e181x2929 : Entry :=
  ⟨((-2403,-1200,396),(-96,-675,-2628),(1260,-2340,555)),0,2,143⟩
/-- Rotation entry 2930 in the panel certificates modulo 181. -/
noncomputable def e181x2930 : Entry :=
  ⟨((189,-1980,-1848),(-1848,1260,-1539),(-1980,-1365,1260)),0,2,149⟩
/-- Rotation entry 2931 in the panel certificates modulo 181. -/
noncomputable def e181x2931 : Entry :=
  ⟨((-360,-2040,-1755),(2523,360,-936),(936,-1755,1848)),0,2,160⟩
/-- Rotation entry 2932 in the panel certificates modulo 181. -/
noncomputable def e181x2932 : Entry :=
  ⟨((-1755,-2040,360),(-936,360,-2523),(-1848,1755,936)),0,2,178⟩
/-- Rotation entry 2933 in the panel certificates modulo 181. -/
noncomputable def e181x2933 : Entry :=
  ⟨((-936,-1755,-1848),(2523,-360,-936),(360,-2040,1755)),0,2,182⟩
/-- Rotation entry 2934 in the panel certificates modulo 181. -/
noncomputable def e181x2934 : Entry := ⟨((2702,-265,-14),(250,2590,-775),(89,770,2602)),2,2,8⟩
/-- Rotation entry 2935 in the panel certificates modulo 181. -/
noncomputable def e181x2935 : Entry := ⟨((2482,-905,626),(151,1810,2018),(1090,1810,-1705)),2,2,11⟩
/-- Rotation entry 2936 in the panel certificates modulo 181. -/
noncomputable def e181x2936 : Entry :=
  ⟨((1150,-410,-2425),(-2089,1250,-1202),(-1298,-2375,-214)),2,2,26⟩
/-- Rotation entry 2937 in the panel certificates modulo 181. -/
noncomputable def e181x2937 : Entry := ⟨((2087,-490,1666),(490,2665,170),(-1666,170,2137)),2,2,40⟩
/-- Rotation entry 2938 in the panel certificates modulo 181. -/
noncomputable def e181x2938 : Entry := ⟨((905,-2534,362),(-1810,-362,1991),(1810,905,1810)),3,6,0⟩
/-- Rotation entry 2939 in the panel certificates modulo 181. -/
noncomputable def e181x2939 : Entry :=
  ⟨((-1440,-2160,-795),(-1620,285,2160),(-1635,1620,-1440)),0,0,32⟩
/-- Rotation entry 2940 in the panel certificates modulo 181. -/
noncomputable def e181x2940 : Entry :=
  ⟨((-1635,-180,-2160),(2160,-360,-1605),(-180,-2685,360)),0,0,38⟩
/-- Rotation entry 2941 in the panel certificates modulo 181. -/
noncomputable def e181x2941 : Entry :=
  ⟨((-1635,-2160,-180),(180,-360,2685),(-2160,1605,360)),0,0,44⟩
/-- Rotation entry 2942 in the panel certificates modulo 181. -/
noncomputable def e181x2942 : Entry :=
  ⟨((-2520,-960,-315),(-660,2205,-1440),(765,-1260,-2280)),0,0,65⟩
/-- Rotation entry 2943 in the panel certificates modulo 181. -/
noncomputable def e181x2943 : Entry :=
  ⟨((2520,-960,-315),(660,2205,-1440),(-765,-1260,-2280)),0,0,68⟩
/-- Rotation entry 2944 in the panel certificates modulo 181. -/
noncomputable def e181x2944 : Entry :=
  ⟨((-960,-2520,315),(-2205,660,-1440),(-1260,765,2280)),0,0,74⟩
/-- Rotation entry 2945 in the panel certificates modulo 181. -/
noncomputable def e181x2945 : Entry := ⟨((2475,-660,900),(-660,900,2475),(-900,-2475,660)),0,0,105⟩
/-- Rotation entry 2946 in the panel certificates modulo 181. -/
noncomputable def e181x2946 : Entry :=
  ⟨((675,-2340,1200),(1500,-675,-2160),(2160,1200,1125)),0,0,133⟩
/-- Rotation entry 2947 in the panel certificates modulo 181. -/
noncomputable def e181x2947 : Entry :=
  ⟨((-1980,-1365,-1260),(-1260,2340,-555),(-1365,-180,2340)),0,0,143⟩
/-- Rotation entry 2948 in the panel certificates modulo 181. -/
noncomputable def e181x2948 : Entry :=
  ⟨((-1145,-1790,-1690),(590,1610,-2105),(2390,-1255,-290)),2,0,6⟩
/-- Rotation entry 2949 in the panel certificates modulo 181. -/
noncomputable def e181x2949 : Entry :=
  ⟨((770,-265,2590),(1490,-2170,-665),(-2135,-1610,470)),2,0,22⟩
/-- Rotation entry 2950 in the panel certificates modulo 181. -/
noncomputable def e181x2950 : Entry := ⟨((-770,310,2585),(2410,-935,830),(-985,-2530,10)),2,0,91⟩
/-- Rotation entry 2951 in the panel certificates modulo 181. -/
noncomputable def e181x2951 : Entry :=
  ⟨((-1145,-590,2390),(-1690,2105,-290),(-1790,-1610,-1255)),2,0,95⟩
/-- Rotation entry 2952 in the panel certificates modulo 181. -/
noncomputable def e181x2952 : Entry := ⟨((410,425,2650),(2425,1090,-550),(1150,-2450,215)),2,0,102⟩
/-- Rotation entry 2953 in the panel certificates modulo 181. -/
noncomputable def e181x2953 : Entry :=
  ⟨((1510,-2030,-985),(1270,-215,2390),(-1865,-1790,830)),2,0,119⟩
/-- Rotation entry 2954 in the panel certificates modulo 181. -/
noncomputable def e181x2954 : Entry :=
  ⟨((-310,-2530,-935),(2585,-10,-830),(-770,985,-2410)),2,0,157⟩
/-- Rotation entry 2955 in the panel certificates modulo 181. -/
noncomputable def e181x2955 : Entry :=
  ⟨((-1705,110,2110),(2090,-310,1705),(-310,-2695,-110)),2,0,171⟩
/-- Rotation entry 2956 in the panel certificates modulo 181. -/
noncomputable def e181x2956 : Entry :=
  ⟨((-2410,-535,-1130),(730,1390,-2215),(1015,-2270,-1090)),2,0,178⟩
/-- Rotation entry 2957 in the panel certificates modulo 181. -/
noncomputable def e181x2957 : Entry :=
  ⟨((1125,-336,2448),(2160,1440,-795),(1200,-2277,-864)),0,6,15⟩
/-- Rotation entry 2958 in the panel certificates modulo 181. -/
noncomputable def e181x2958 : Entry :=
  ⟨((-675,-444,2592),(-1500,-2133,-756),(2160,-1620,285)),0,6,26⟩
/-- Rotation entry 2959 in the panel certificates modulo 181. -/
noncomputable def e181x2959 : Entry :=
  ⟨((-315,-2592,-744),(-1440,795,-2160),(-2280,-144,1467)),0,6,33⟩
/-- Rotation entry 2960 in the panel certificates modulo 181. -/
noncomputable def e181x2960 : Entry :=
  ⟨((-900,-957,2376),(-660,2520,765),(-2475,-324,-1068)),0,6,77⟩
/-- Rotation entry 2961 in the panel certificates modulo 181. -/
noncomputable def e181x2961 : Entry :=
  ⟨((2160,-744,1467),(-1440,315,2280),(-795,-2592,-144)),0,6,79⟩
/-- Rotation entry 2962 in the panel certificates modulo 181. -/
noncomputable def e181x2962 : Entry := ⟨((1440,-2277,336),(795,864,2448),(2160,1200,-1125)),0,6,107⟩
/-- Rotation entry 2963 in the panel certificates modulo 181. -/
noncomputable def e181x2963 : Entry :=
  ⟨((-2340,-1200,675),(-1365,2196,-828),(180,1053,2496)),0,6,109⟩
/-- Rotation entry 2964 in the panel certificates modulo 181. -/
noncomputable def e181x2964 : Entry :=
  ⟨((-1440,-2277,336),(-795,864,2448),(-2160,1200,-1125)),0,6,114⟩
/-- Rotation entry 2965 in the panel certificates modulo 181. -/
noncomputable def e181x2965 : Entry := ⟨((660,-900,2475),(-1440,2013,1116),(2205,1584,-12)),0,6,121⟩
/-- Rotation entry 2966 in the panel certificates modulo 181. -/
noncomputable def e181x2966 : Entry :=
  ⟨((2205,12,1584),(-1440,-1116,2013),(660,-2475,-900)),0,6,122⟩
/-- Rotation entry 2967 in the panel certificates modulo 181. -/
noncomputable def e181x2967 : Entry :=
  ⟨((-360,-2040,-1755),(-2160,-837,1416),(1605,-1584,1512)),0,6,160⟩
/-- Rotation entry 2968 in the panel certificates modulo 181. -/
noncomputable def e181x2968 : Entry :=
  ⟨((-360,-2523,-936),(-1755,936,-1848),(-2040,-360,1755)),0,6,167⟩
/-- Rotation entry 2969 in the panel certificates modulo 181. -/
noncomputable def e181x2969 : Entry :=
  ⟨((1620,-1836,1173),(765,1848,1836),(2040,765,-1620)),0,6,172⟩
/-- Rotation entry 2970 in the panel certificates modulo 181. -/
noncomputable def e181x2970 : Entry :=
  ⟨((-490,-1666,-2087),(-170,2137,-1666),(2665,-170,-490)),2,6,27⟩
/-- Rotation entry 2971 in the panel certificates modulo 181. -/
noncomputable def e181x2971 : Entry :=
  ⟨((-1610,-1514,1577),(-2135,1510,-730),(-470,-1673,-2086)),2,6,147⟩
/-- Rotation entry 2972 in the panel certificates modulo 181. -/
noncomputable def e181x2972 : Entry :=
  ⟨((-1810,-1810,-905),(-905,-362,2534),(1810,-1991,362)),2,5,0⟩
/-- Rotation entry 2973 in the panel certificates modulo 181. -/
noncomputable def e181x2973 : Entry := ⟨((1810,-1810,-905),(905,-362,2534),(-1810,-1991,362)),3,5,0⟩
/-- Rotation entry 2974 in the panel certificates modulo 181. -/
noncomputable def e181x2974 : Entry := ⟨((-1991,-1810,-362),(362,-905,2534),(-1810,1810,905)),3,3,0⟩
/-- Rotation entry 2975 in the panel certificates modulo 181. -/
noncomputable def e181x2975 : Entry := ⟨((-905,-2534,362),(1810,-362,1991),(-1810,905,1810)),2,6,0⟩
/-- Rotation entry 2976 in the panel certificates modulo 181. -/
noncomputable def e181x2976 : Entry := ⟨((2160,-1605,360),(-180,360,2685),(-1635,-2160,180)),0,0,43⟩
/-- Rotation entry 2977 in the panel certificates modulo 181. -/
noncomputable def e181x2977 : Entry :=
  ⟨((1980,-1365,-1260),(1260,2340,-555),(1365,-180,2340)),0,0,142⟩
/-- Rotation entry 2978 in the panel certificates modulo 181. -/
noncomputable def e181x2978 : Entry :=
  ⟨((1145,-1790,-1690),(-590,1610,-2105),(-2390,-1255,-290)),3,0,3⟩
/-- Rotation entry 2979 in the panel certificates modulo 181. -/
noncomputable def e181x2979 : Entry :=
  ⟨((-1790,-1390,1495),(-1990,745,-1690),(455,-2210,-1510)),3,0,14⟩
/-- Rotation entry 2980 in the panel certificates modulo 181. -/
noncomputable def e181x2980 : Entry :=
  ⟨((1610,-2135,470),(2170,1490,-665),(-265,-770,-2590)),3,0,19⟩
/-- Rotation entry 2981 in the panel certificates modulo 181. -/
noncomputable def e181x2981 : Entry :=
  ⟨((-770,-265,2590),(-1490,-2170,-665),(2135,-1610,470)),3,0,27⟩
/-- Rotation entry 2982 in the panel certificates modulo 181. -/
noncomputable def e181x2982 : Entry :=
  ⟨((-1510,-455,2210),(1495,1790,1390),(1690,-1990,745)),3,0,31⟩
/-- Rotation entry 2983 in the panel certificates modulo 181. -/
noncomputable def e181x2983 : Entry :=
  ⟨((1970,-1865,110),(535,410,-2630),(-1790,-1930,-665)),3,0,49⟩
/-- Rotation entry 2984 in the panel certificates modulo 181. -/
noncomputable def e181x2984 : Entry :=
  ⟨((290,-2105,-1690),(1255,1610,-1790),(2390,-590,1145)),3,0,73⟩
/-- Rotation entry 2985 in the panel certificates modulo 181. -/
noncomputable def e181x2985 : Entry := ⟨((770,310,2585),(-2410,-935,830),(985,-2530,10)),3,0,90⟩
/-- Rotation entry 2986 in the panel certificates modulo 181. -/
noncomputable def e181x2986 : Entry :=
  ⟨((-410,425,2650),(-2425,1090,-550),(-1150,-2450,215)),3,0,95⟩
/-- Rotation entry 2987 in the panel certificates modulo 181. -/
noncomputable def e181x2987 : Entry :=
  ⟨((1145,-590,2390),(1690,2105,-290),(1790,-1610,-1255)),3,0,102⟩
/-- Rotation entry 2988 in the panel certificates modulo 181. -/
noncomputable def e181x2988 : Entry :=
  ⟨((-1510,-2030,-985),(-1270,-215,2390),(1865,-1790,830)),3,0,122⟩
/-- Rotation entry 2989 in the panel certificates modulo 181. -/
noncomputable def e181x2989 : Entry := ⟨((1225,-2350,-590),(2410,1250,25),(250,-535,2650)),3,0,147⟩
/-- Rotation entry 2990 in the panel certificates modulo 181. -/
noncomputable def e181x2990 : Entry := ⟨((310,-2530,-935),(-2585,-10,-830),(770,985,-2410)),3,0,156⟩
/-- Rotation entry 2991 in the panel certificates modulo 181. -/
noncomputable def e181x2991 : Entry :=
  ⟨((1330,-910,2185),(1735,-1330,-1610),(-1610,-2185,70)),3,0,160⟩
/-- Rotation entry 2992 in the panel certificates modulo 181. -/
noncomputable def e181x2992 : Entry :=
  ⟨((2410,-535,-1130),(-730,1390,-2215),(-1015,-2270,-1090)),3,0,171⟩
/-- Rotation entry 2993 in the panel certificates modulo 181. -/
noncomputable def e181x2993 : Entry :=
  ⟨((1705,110,2110),(-2090,-310,1705),(310,-2695,-110)),3,0,178⟩
/-- Rotation entry 2994 in the panel certificates modulo 181. -/
noncomputable def e181x2994 : Entry :=
  ⟨((-1125,-336,2448),(-2160,1440,-795),(-1200,-2277,-864)),0,6,18⟩
/-- Rotation entry 2995 in the panel certificates modulo 181. -/
noncomputable def e181x2995 : Entry :=
  ⟨((675,-444,2592),(1500,-2133,-756),(-2160,-1620,285)),0,6,23⟩
/-- Rotation entry 2996 in the panel certificates modulo 181. -/
noncomputable def e181x2996 : Entry := ⟨((315,-2592,-744),(1440,795,-2160),(2280,-144,1467)),0,6,40⟩
/-- Rotation entry 2997 in the panel certificates modulo 181. -/
noncomputable def e181x2997 : Entry := ⟨((900,-957,2376),(660,2520,765),(2475,-324,-1068)),0,6,72⟩
/-- Rotation entry 2998 in the panel certificates modulo 181. -/
noncomputable def e181x2998 : Entry := ⟨((-2160,-744,1467),(1440,315,2280),(795,-2592,-144)),0,6,86⟩
/-- Rotation entry 2999 in the panel certificates modulo 181. -/
noncomputable def e181x2999 : Entry :=
  ⟨((2340,-1200,675),(1365,2196,-828),(-180,1053,2496)),0,6,112⟩
/-- Rotation entry 3000 in the panel certificates modulo 181. -/
noncomputable def e181x3000 : Entry :=
  ⟨((-2205,12,1584),(1440,-1116,2013),(-660,-2475,-900)),0,6,119⟩
/-- Rotation entry 3001 in the panel certificates modulo 181. -/
noncomputable def e181x3001 : Entry :=
  ⟨((-660,-900,2475),(1440,2013,1116),(-2205,1584,-12)),0,6,120⟩
/-- Rotation entry 3002 in the panel certificates modulo 181. -/
noncomputable def e181x3002 : Entry :=
  ⟨((360,-2040,-1755),(2160,-837,1416),(-1605,-1584,1512)),0,6,165⟩
/-- Rotation entry 3003 in the panel certificates modulo 181. -/
noncomputable def e181x3003 : Entry :=
  ⟨((360,-2523,-936),(1755,936,-1848),(2040,-360,1755)),0,6,170⟩
/-- Rotation entry 3004 in the panel certificates modulo 181. -/
noncomputable def e181x3004 : Entry :=
  ⟨((-1620,-1836,1173),(-765,1848,1836),(-2040,765,-1620)),0,6,177⟩
/-- Rotation entry 3005 in the panel certificates modulo 181. -/
noncomputable def e181x3005 : Entry := ⟨((490,-1666,-2087),(170,2137,-1666),(2665,170,490)),3,6,22⟩
/-- Rotation entry 3006 in the panel certificates modulo 181. -/
noncomputable def e181x3006 : Entry :=
  ⟨((1610,-1514,1577),(2135,1510,-730),(470,-1673,-2086)),3,6,154⟩
/-- Rotation entry 3007 in the panel certificates modulo 181. -/
noncomputable def e181x3007 : Entry := ⟨((-2534,-905,362),(-905,1810,-1810),(-362,1810,1991)),2,3,0⟩
/-- Rotation entry 3008 in the panel certificates modulo 181. -/
noncomputable def e181x3008 : Entry :=
  ⟨((1145,-1790,-1690),(590,-1610,2105),(-2390,-1255,-290)),3,0,3⟩
/-- Rotation entry 3009 in the panel certificates modulo 181. -/
noncomputable def e181x3009 : Entry := ⟨((-2665,-170,-490),(-290,2615,670),(-430,-710,2585)),3,0,22⟩
/-- Rotation entry 3010 in the panel certificates modulo 181. -/
noncomputable def e181x3010 : Entry :=
  ⟨((425,-2450,-1090),(-2650,-215,-550),(-410,-1150,2425)),3,0,34⟩
/-- Rotation entry 3011 in the panel certificates modulo 181. -/
noncomputable def e181x3011 : Entry := ⟨((590,-2135,-1570),(2615,730,-10),(-430,1510,-2215)),3,0,89⟩
/-- Rotation entry 3012 in the panel certificates modulo 181. -/
noncomputable def e181x3012 : Entry :=
  ⟨((-1690,-2105,290),(1145,-590,2390),(-1790,1610,1255)),3,0,102⟩
/-- Rotation entry 3013 in the panel certificates modulo 181. -/
noncomputable def e181x3013 : Entry :=
  ⟨((1015,-730,2410),(1090,-2215,-1130),(-2270,-1390,535)),3,0,118⟩
/-- Rotation entry 3014 in the panel certificates modulo 181. -/
noncomputable def e181x3014 : Entry :=
  ⟨((-2170,-1610,-265),(-1490,2135,-770),(665,-470,-2590)),3,0,128⟩
/-- Rotation entry 3015 in the panel certificates modulo 181. -/
noncomputable def e181x3015 : Entry :=
  ⟨((590,-2615,-430),(1570,-10,2215),(-2135,-730,1510)),3,0,144⟩
/-- Rotation entry 3016 in the panel certificates modulo 181. -/
noncomputable def e181x3016 : Entry :=
  ⟨((-2185,70,1610),(-1330,-1610,-1735),(910,-2185,1330)),3,0,163⟩
/-- Rotation entry 3017 in the panel certificates modulo 181. -/
noncomputable def e181x3017 : Entry :=
  ⟨((-1250,-535,2350),(2410,-250,1225),(25,-2650,-590)),3,0,168⟩
/-- Rotation entry 3018 in the panel certificates modulo 181. -/
noncomputable def e181x3018 : Entry :=
  ⟨((2185,-1330,910),(1610,1735,-1330),(-70,-1610,-2185)),3,0,175⟩
/-- Rotation entry 3019 in the panel certificates modulo 181. -/
noncomputable def e181x3019 : Entry :=
  ⟨((-2090,-310,1705),(1705,110,2110),(310,-2695,-110)),3,0,178⟩
/-- Rotation entry 3020 in the panel certificates modulo 181. -/
noncomputable def e181x3020 : Entry := ⟨((-1629,0,2172),(2160,285,1620),(228,-2700,171)),0,3,27⟩
/-- Rotation entry 3021 in the panel certificates modulo 181. -/
noncomputable def e181x3021 : Entry :=
  ⟨((-315,-1440,-2280),(2592,-795,144),(-744,-2160,1467)),0,3,57⟩
/-- Rotation entry 3022 in the panel certificates modulo 181. -/
noncomputable def e181x3022 : Entry :=
  ⟨((-1851,-1440,1368),(-1368,2280,549),(-1440,-315,-2280)),0,3,86⟩
/-- Rotation entry 3023 in the panel certificates modulo 181. -/
noncomputable def e181x3023 : Entry := ⟨((675,-2340,-1200),(2628,555,396),(-96,-1260,2403)),0,3,107⟩
/-- Rotation entry 3024 in the panel certificates modulo 181. -/
noncomputable def e181x3024 : Entry :=
  ⟨((-675,-2160,-1500),(2592,-285,-756),(444,-1620,2133)),0,3,112⟩
/-- Rotation entry 3025 in the panel certificates modulo 181. -/
noncomputable def e181x3025 : Entry :=
  ⟨((-2013,-1440,-1116),(900,660,-2475),(-1584,2205,12)),0,3,119⟩
/-- Rotation entry 3026 in the panel certificates modulo 181. -/
noncomputable def e181x3026 : Entry :=
  ⟨((-2475,-660,-900),(-12,2205,-1584),(-1116,1440,2013)),0,3,120⟩
/-- Rotation entry 3027 in the panel certificates modulo 181. -/
noncomputable def e181x3027 : Entry :=
  ⟨((900,-660,2475),(-2376,765,1068),(-957,-2520,-324)),0,3,122⟩
/-- Rotation entry 3028 in the panel certificates modulo 181. -/
noncomputable def e181x3028 : Entry :=
  ⟨((2403,-1200,396),(96,-675,-2628),(-1260,-2340,555)),0,3,142⟩
/-- Rotation entry 3029 in the panel certificates modulo 181. -/
noncomputable def e181x3029 : Entry :=
  ⟨((180,-2340,-1365),(-1053,1200,-2196),(-2496,-675,828)),0,3,145⟩
/-- Rotation entry 3030 in the panel certificates modulo 181. -/
noncomputable def e181x3030 : Entry :=
  ⟨((-189,-1980,-1848),(1848,1260,-1539),(1980,-1365,1260)),0,3,152⟩
/-- Rotation entry 3031 in the panel certificates modulo 181. -/
noncomputable def e181x3031 : Entry :=
  ⟨((360,-2040,-1755),(-2523,360,-936),(-936,-1755,1848)),0,3,165⟩
/-- Rotation entry 3032 in the panel certificates modulo 181. -/
noncomputable def e181x3032 : Entry :=
  ⟨((-1584,-1605,1512),(-837,2160,1416),(2040,-360,1755)),0,3,170⟩
/-- Rotation entry 3033 in the panel certificates modulo 181. -/
noncomputable def e181x3033 : Entry := ⟨((1755,-2040,360),(936,360,-2523),(1848,1755,936)),0,3,171⟩
/-- Rotation entry 3034 in the panel certificates modulo 181. -/
noncomputable def e181x3034 : Entry :=
  ⟨((936,-1755,-1848),(-2523,-360,-936),(-360,-2040,1755)),0,3,179⟩
/-- Rotation entry 3035 in the panel certificates modulo 181. -/
noncomputable def e181x3035 : Entry := ⟨((396,-2685,72),(2580,360,-765),(747,180,2604)),0,3,181⟩
/-- Rotation entry 3036 in the panel certificates modulo 181. -/
noncomputable def e181x3036 : Entry := ⟨((-2702,-265,-14),(-250,2590,-775),(-89,770,2602)),3,3,1⟩
/-- Rotation entry 3037 in the panel certificates modulo 181. -/
noncomputable def e181x3037 : Entry :=
  ⟨((-2482,-905,626),(-151,1810,2018),(-1090,1810,-1705)),3,3,10⟩
/-- Rotation entry 3038 in the panel certificates modulo 181. -/
noncomputable def e181x3038 : Entry :=
  ⟨((-1150,-410,-2425),(2089,1250,-1202),(1298,-2375,-214)),3,3,23⟩
/-- Rotation entry 3039 in the panel certificates modulo 181. -/
noncomputable def e181x3039 : Entry := ⟨((-2087,-490,1666),(-490,2665,170),(1666,170,2137)),3,3,33⟩
/-- Rotation entry 3040 in the panel certificates modulo 181. -/
noncomputable def e181x3040 : Entry := ⟨((-1991,-362,-1810),(362,2534,-905),(-1810,905,1810)),2,4,0⟩
/-- Rotation entry 3041 in the panel certificates modulo 181. -/
noncomputable def e181x3041 : Entry := ⟨((-2534,362,-905),(905,1810,-1810),(-362,1991,1810)),3,4,0⟩
/-- Rotation entry 3042 in the panel certificates modulo 181. -/
noncomputable def e181x3042 : Entry := ⟨((-2160,360,-1605),(180,2685,360),(-1635,-180,2160)),0,0,37⟩
/-- Rotation entry 3043 in the panel certificates modulo 181. -/
noncomputable def e181x3043 : Entry :=
  ⟨((-660,-2520,765),(2205,-960,-1260),(-1440,-315,-2280)),0,0,86⟩
/-- Rotation entry 3044 in the panel certificates modulo 181. -/
noncomputable def e181x3044 : Entry := ⟨((-660,900,2475),(2475,-660,900),(-900,-2475,660)),0,0,105⟩
/-- Rotation entry 3045 in the panel certificates modulo 181. -/
noncomputable def e181x3045 : Entry :=
  ⟨((-2580,765,-360),(765,1620,-2040),(-360,-2040,-1755)),0,0,160⟩
/-- Rotation entry 3046 in the panel certificates modulo 181. -/
noncomputable def e181x3046 : Entry :=
  ⟨((-935,-1270,-2210),(2110,935,-1430),(1430,-2210,665)),3,0,88⟩
/-- Rotation entry 3047 in the panel certificates modulo 181. -/
noncomputable def e181x3047 : Entry :=
  ⟨((-1620,1440,1635),(1557,-660,2124),(-1524,-2205,432)),0,3,19⟩
/-- Rotation entry 3048 in the panel certificates modulo 181. -/
noncomputable def e181x3048 : Entry :=
  ⟨((-1251,-2160,1068),(-1440,1635,1620),(1932,-180,1899)),0,3,24⟩
/-- Rotation entry 3049 in the panel certificates modulo 181. -/
noncomputable def e181x3049 : Entry := ⟨((-2172,0,-1629),(171,2700,-228),(1620,-285,-2160)),0,3,32⟩
/-- Rotation entry 3050 in the panel certificates modulo 181. -/
noncomputable def e181x3050 : Entry :=
  ⟨((-432,-2205,-1524),(-1635,1440,-1620),(2124,660,-1557)),0,3,34⟩
/-- Rotation entry 3051 in the panel certificates modulo 181. -/
noncomputable def e181x3051 : Entry :=
  ⟨((-837,-2040,-1584),(-1416,1755,-1512),(2160,360,-1605)),0,3,36⟩
/-- Rotation entry 3052 in the panel certificates modulo 181. -/
noncomputable def e181x3052 : Entry :=
  ⟨((-2283,1260,-756),(1260,960,-2205),(-756,-2205,-1392)),0,3,63⟩
/-- Rotation entry 3053 in the panel certificates modulo 181. -/
noncomputable def e181x3053 : Entry :=
  ⟨((-2091,-1620,-612),(-1188,2040,-1341),(1260,-765,-2280)),0,3,74⟩
/-- Rotation entry 3054 in the panel certificates modulo 181. -/
noncomputable def e181x3054 : Entry :=
  ⟨((963,-2340,-984),(1116,-555,2412),(-2280,-1260,765)),0,3,100⟩
/-- Rotation entry 3055 in the panel certificates modulo 181. -/
noncomputable def e181x3055 : Entry := ⟨((-1260,-2340,555),(2403,-1200,396),(-96,675,2628)),0,3,142⟩
/-- Rotation entry 3056 in the panel certificates modulo 181. -/
noncomputable def e181x3056 : Entry :=
  ⟨((-2523,360,-936),(-360,2040,1755),(936,1755,-1848)),0,3,165⟩
/-- Rotation entry 3057 in the panel certificates modulo 181. -/
noncomputable def e181x3057 : Entry :=
  ⟨((-1755,360,2040),(1416,2160,837),(-1512,1605,-1584)),0,3,175⟩
/-- Rotation entry 3058 in the panel certificates modulo 181. -/
noncomputable def e181x3058 : Entry :=
  ⟨((-2523,-360,-936),(936,-1755,-1848),(360,2040,-1755)),0,3,179⟩
/-- Rotation entry 3059 in the panel certificates modulo 181. -/
noncomputable def e181x3059 : Entry := ⟨((905,2534,-362),(1810,-905,-1810),(1810,-362,1991)),2,6,0⟩
/-- Rotation entry 3060 in the panel certificates modulo 181. -/
noncomputable def e181x3060 : Entry :=
  ⟨((-905,2534,-362),(-1810,-905,-1810),(-1810,-362,1991)),3,6,0⟩
/-- Rotation entry 3061 in the panel certificates modulo 181. -/
noncomputable def e181x3061 : Entry := ⟨((1810,1991,362),(905,-362,-2534),(1810,-1810,905)),4,6,0⟩
/-- Rotation entry 3062 in the panel certificates modulo 181. -/
noncomputable def e181x3062 : Entry := ⟨((2615,170,710),(290,-2665,-430),(-670,-490,2585)),1,0,124⟩
/-- Rotation entry 3063 in the panel certificates modulo 181. -/
noncomputable def e181x3063 : Entry := ⟨((660,2628,171),(-765,360,-2580),(2520,-579,-828)),0,6,163⟩
/-- Rotation entry 3064 in the panel certificates modulo 181. -/
noncomputable def e181x3064 : Entry :=
  ⟨((-360,2523,936),(-2040,360,-1755),(1755,936,-1848)),0,6,170⟩
/-- Rotation entry 3065 in the panel certificates modulo 181. -/
noncomputable def e181x3065 : Entry :=
  ⟨((830,2222,-1321),(-1865,-446,-1922),(1790,-1495,-1390)),1,6,18⟩
/-- Rotation entry 3066 in the panel certificates modulo 181. -/
noncomputable def e181x3066 : Entry :=
  ⟨((-2160,1440,-795),(-1125,-336,2448),(1200,2277,864)),0,6,18⟩
/-- Rotation entry 3067 in the panel certificates modulo 181. -/
noncomputable def e181x3067 : Entry :=
  ⟨((2210,1430,665),(935,-2110,1430),(1270,-935,-2210)),1,0,102⟩
/-- Rotation entry 3068 in the panel certificates modulo 181. -/
noncomputable def e181x3068 : Entry :=
  ⟨((1225,-590,2350),(2410,25,-1250),(-250,-2650,-535)),1,0,150⟩
/-- Rotation entry 3069 in the panel certificates modulo 181. -/
noncomputable def e181x3069 : Entry := ⟨((900,1584,2013),(2475,12,-1116),(660,-2205,1440)),0,6,65⟩
/-- Rotation entry 3070 in the panel certificates modulo 181. -/
noncomputable def e181x3070 : Entry := ⟨((2205,1260,-960),(1440,-2280,315),(660,765,2520)),0,0,82⟩
/-- Rotation entry 3071 in the panel certificates modulo 181. -/
noncomputable def e181x3071 : Entry :=
  ⟨((-1260,1980,1365),(-2340,-1365,-180),(555,-1260,2340)),0,0,137⟩
/-- Rotation entry 3072 in the panel certificates modulo 181. -/
noncomputable def e181x3072 : Entry := ⟨((360,-1755,2040),(2580,-360,-765),(765,2040,1620)),0,0,161⟩
/-- Rotation entry 3073 in the panel certificates modulo 181. -/
noncomputable def e181x3073 : Entry := ⟨((590,2105,1610),(-1145,1690,-1790),(2390,290,-1255)),1,0,2⟩
/-- Rotation entry 3074 in the panel certificates modulo 181. -/
noncomputable def e181x3074 : Entry :=
  ⟨((-710,-1895,1810),(1990,-1610,-905),(1705,1090,1810)),1,0,12⟩
/-- Rotation entry 3075 in the panel certificates modulo 181. -/
noncomputable def e181x3075 : Entry := ⟨((550,2650,-215),(2425,-410,1150),(-1090,425,2450)),1,0,17⟩
/-- Rotation entry 3076 in the panel certificates modulo 181. -/
noncomputable def e181x3076 : Entry :=
  ⟨((-455,-2210,1510),(-1790,1390,1495),(1990,745,1690)),1,0,20⟩
/-- Rotation entry 3077 in the panel certificates modulo 181. -/
noncomputable def e181x3077 : Entry := ⟨((1865,1970,110),(-410,535,-2630),(-1930,1790,665)),1,0,35⟩
/-- Rotation entry 3078 in the panel certificates modulo 181. -/
noncomputable def e181x3078 : Entry :=
  ⟨((425,-1090,2450),(410,-2425,-1150),(-2650,-550,215)),1,0,42⟩
/-- Rotation entry 3079 in the panel certificates modulo 181. -/
noncomputable def e181x3079 : Entry := ⟨((2630,110,665),(535,-1970,-1790),(410,1865,-1930)),1,0,75⟩
/-- Rotation entry 3080 in the panel certificates modulo 181. -/
noncomputable def e181x3080 : Entry :=
  ⟨((-905,1810,1810),(-1990,-1705,710),(1610,-1090,1895)),1,0,136⟩
/-- Rotation entry 3081 in the panel certificates modulo 181. -/
noncomputable def e181x3081 : Entry :=
  ⟨((-590,1225,2350),(-2650,-250,-535),(25,2410,-1250)),1,0,149⟩
/-- Rotation entry 3082 in the panel certificates modulo 181. -/
noncomputable def e181x3082 : Entry := ⟨((-770,2410,985),(310,-935,2530),(2585,830,-10)),1,0,158⟩
/-- Rotation entry 3083 in the panel certificates modulo 181. -/
noncomputable def e181x3083 : Entry :=
  ⟨((2215,1390,730),(1090,-2270,1015),(1130,-535,-2410)),1,0,160⟩
/-- Rotation entry 3084 in the panel certificates modulo 181. -/
noncomputable def e181x3084 : Entry :=
  ⟨((2030,1015,1490),(1735,-490,-2030),(-490,2470,-1015)),3,0,2⟩
/-- Rotation entry 3085 in the panel certificates modulo 181. -/
noncomputable def e181x3085 : Entry := ⟨((590,-1610,2105),(1145,-1790,-1690),(2390,1255,290)),3,0,3⟩
/-- Rotation entry 3086 in the panel certificates modulo 181. -/
noncomputable def e181x3086 : Entry := ⟨((-1895,710,1810),(1090,-1705,1810),(1610,1990,905)),3,0,12⟩
/-- Rotation entry 3087 in the panel certificates modulo 181. -/
noncomputable def e181x3087 : Entry := ⟨((550,215,2650),(2425,-1150,-410),(1090,2450,-425)),3,0,20⟩
/-- Rotation entry 3088 in the panel certificates modulo 181. -/
noncomputable def e181x3088 : Entry := ⟨((290,670,2615),(-2665,490,170),(-430,-2585,710)),3,0,24⟩
/-- Rotation entry 3089 in the panel certificates modulo 181. -/
noncomputable def e181x3089 : Entry := ⟨((2585,-710,-430),(-490,-170,-2665),(670,2615,-290)),3,0,42⟩
/-- Rotation entry 3090 in the panel certificates modulo 181. -/
noncomputable def e181x3090 : Entry := ⟨((2615,10,-730),(-430,2215,-1510),(590,1570,2135)),3,0,63⟩
/-- Rotation entry 3091 in the panel certificates modulo 181. -/
noncomputable def e181x3091 : Entry :=
  ⟨((2375,-1250,410),(-950,-2215,-1250),(-910,-950,2375)),3,0,65⟩
/-- Rotation entry 3092 in the panel certificates modulo 181. -/
noncomputable def e181x3092 : Entry := ⟨((-310,-770,2585),(-2530,985,-10),(-935,-2410,-830)),3,0,75⟩
/-- Rotation entry 3093 in the panel certificates modulo 181. -/
noncomputable def e181x3093 : Entry := ⟨((2650,425,-410),(-215,2450,1150),(550,-1090,2425)),3,0,83⟩
/-- Rotation entry 3094 in the panel certificates modulo 181. -/
noncomputable def e181x3094 : Entry :=
  ⟨((1145,-590,2390),(-1690,-2105,290),(1790,-1610,-1255)),3,0,102⟩
/-- Rotation entry 3095 in the panel certificates modulo 181. -/
noncomputable def e181x3095 : Entry :=
  ⟨((-665,-910,2470),(-2470,-665,-910),(910,-2470,-665)),3,0,106⟩
/-- Rotation entry 3096 in the panel certificates modulo 181. -/
noncomputable def e181x3096 : Entry := ⟨((-170,2615,-710),(2665,290,430),(-490,670,2585)),3,0,110⟩
/-- Rotation entry 3097 in the panel certificates modulo 181. -/
noncomputable def e181x3097 : Entry :=
  ⟨((215,1270,2390),(1790,-1865,830),(-2030,-1510,985)),3,0,121⟩
/-- Rotation entry 3098 in the panel certificates modulo 181. -/
noncomputable def e181x3098 : Entry := ⟨((-1510,730,2135),(-2215,10,-1570),(430,2615,-590)),3,0,136⟩
/-- Rotation entry 3099 in the panel certificates modulo 181. -/
noncomputable def e181x3099 : Entry := ⟨((2650,-250,535),(590,1225,-2350),(-25,2410,1250)),3,0,142⟩
/-- Rotation entry 3100 in the panel certificates modulo 181. -/
noncomputable def e181x3100 : Entry := ⟨((730,2135,1510),(2615,-590,-430),(-10,1570,-2215)),3,0,149⟩
/-- Rotation entry 3101 in the panel certificates modulo 181. -/
noncomputable def e181x3101 : Entry := ⟨((-985,2410,770),(-10,-830,2585),(2530,935,310)),3,0,150⟩
/-- Rotation entry 3102 in the panel certificates modulo 181. -/
noncomputable def e181x3102 : Entry := ⟨((-1250,-25,2410),(535,-2650,250),(2350,590,1225)),3,0,158⟩
/-- Rotation entry 3103 in the panel certificates modulo 181. -/
noncomputable def e181x3103 : Entry :=
  ⟨((2695,-310,-110),(-110,-1705,2110),(310,2090,1705)),3,0,169⟩
/-- Rotation entry 3104 in the panel certificates modulo 181. -/
noncomputable def e181x3104 : Entry := ⟨((250,-1225,2410),(2650,590,25),(-535,2350,1250)),3,0,174⟩
/-- Rotation entry 3105 in the panel certificates modulo 181. -/
noncomputable def e181x3105 : Entry := ⟨((-360,2685,-180),(2580,396,747),(-765,72,2604)),0,6,3⟩
/-- Rotation entry 3106 in the panel certificates modulo 181. -/
noncomputable def e181x3106 : Entry := ⟨((2700,-171,228),(0,-2172,-1629),(285,1620,-2160)),0,6,17⟩
/-- Rotation entry 3107 in the panel certificates modulo 181. -/
noncomputable def e181x3107 : Entry :=
  ⟨((660,2124,-1557),(1440,-1635,-1620),(2205,432,1524)),0,6,24⟩
/-- Rotation entry 3108 in the panel certificates modulo 181. -/
noncomputable def e181x3108 : Entry :=
  ⟨((1620,1899,1068),(-1440,1932,-1251),(1635,-180,-2160)),0,6,35⟩
/-- Rotation entry 3109 in the panel certificates modulo 181. -/
noncomputable def e181x3109 : Entry := ⟨((315,-216,2688),(-2520,-987,216),(960,-2520,-315)),0,6,81⟩
/-- Rotation entry 3110 in the panel certificates modulo 181. -/
noncomputable def e181x3110 : Entry := ⟨((2580,-171,828),(765,-660,-2520),(360,2628,-579)),0,6,92⟩
/-- Rotation entry 3111 in the panel certificates modulo 181. -/
noncomputable def e181x3111 : Entry := ⟨((2520,957,324),(660,-900,-2475),(765,-2376,1068)),0,6,105⟩
/-- Rotation entry 3112 in the panel certificates modulo 181. -/
noncomputable def e181x3112 : Entry :=
  ⟨((1605,1944,1008),(-360,1467,-2256),(-2160,1200,1125)),0,6,128⟩
/-- Rotation entry 3113 in the panel certificates modulo 181. -/
noncomputable def e181x3113 : Entry :=
  ⟨((360,2256,1467),(-2160,1125,-1200),(-1605,-1008,1944)),0,6,132⟩
/-- Rotation entry 3114 in the panel certificates modulo 181. -/
noncomputable def e181x3114 : Entry :=
  ⟨((-180,2691,312),(-1365,180,-2340),(2340,312,-1341)),0,6,142⟩
/-- Rotation entry 3115 in the panel certificates modulo 181. -/
noncomputable def e181x3115 : Entry := ⟨((-2185,518,1526),(-70,-2599,782),(1610,590,2105)),1,6,52⟩
/-- Rotation entry 3116 in the panel certificates modulo 181. -/
noncomputable def e181x3116 : Entry := ⟨((985,2530,10),(2390,-934,887),(-830,313,2566)),1,6,65⟩
/-- Rotation entry 3117 in the panel certificates modulo 181. -/
noncomputable def e181x3117 : Entry :=
  ⟨((2090,-1550,-775),(-310,-1529,2222),(1705,1622,1354)),3,6,52⟩
/-- Rotation entry 3118 in the panel certificates modulo 181. -/
noncomputable def e181x3118 : Entry :=
  ⟨((2590,665,-470),(-250,-842,-2569),(-775,2494,-742)),3,6,124⟩
/-- Rotation entry 3119 in the panel certificates modulo 181. -/
noncomputable def e181x3119 : Entry := ⟨((985,1526,-2018),(2410,-1225,250),(770,1882,1799)),3,6,166⟩
/-- Rotation entry 3120 in the panel certificates modulo 181. -/
noncomputable def e181x3120 : Entry :=
  ⟨((1810,1090,1705),(-905,-1610,1990),(1810,-1895,-710)),1,0,53⟩
/-- Rotation entry 3121 in the panel certificates modulo 181. -/
noncomputable def e181x3121 : Entry :=
  ⟨((905,-1990,1610),(1810,-710,-1895),(1810,1705,1090)),1,0,54⟩
/-- Rotation entry 3122 in the panel certificates modulo 181. -/
noncomputable def e181x3122 : Entry :=
  ⟨((590,2390,1145),(-2105,-290,1690),(-1610,1255,-1790)),1,0,89⟩
/-- Rotation entry 3123 in the panel certificates modulo 181. -/
noncomputable def e181x3123 : Entry := ⟨((1570,2215,10),(2135,-1510,-730),(590,-430,2615)),1,0,145⟩
/-- Rotation entry 3124 in the panel certificates modulo 181. -/
noncomputable def e181x3124 : Entry :=
  ⟨((70,2185,-1610),(1610,-1330,-1735),(2185,910,1330)),1,0,171⟩
/-- Rotation entry 3125 in the panel certificates modulo 181. -/
noncomputable def e181x3125 : Entry :=
  ⟨((-1620,1557,1524),(-1440,660,-2205),(-1635,-2124,432)),0,6,62⟩
/-- Rotation entry 3126 in the panel certificates modulo 181. -/
noncomputable def e181x3126 : Entry := ⟨((-315,960,2520),(-960,2331,-1008),(2520,1008,-69)),0,6,97⟩
/-- Rotation entry 3127 in the panel certificates modulo 181. -/
noncomputable def e181x3127 : Entry :=
  ⟨((-1255,2390,290),(-1610,-590,-2105),(-1790,-1145,1690)),1,0,52⟩
/-- Rotation entry 3128 in the panel certificates modulo 181. -/
noncomputable def e181x3128 : Entry :=
  ⟨((-665,2590,-470),(-1490,-770,-2135),(-2170,-265,1610)),1,0,132⟩
/-- Rotation entry 3129 in the panel certificates modulo 181. -/
noncomputable def e181x3129 : Entry := ⟨((2040,-360,1755),(765,2580,-360),(-1620,765,2040)),0,0,170⟩
/-- Rotation entry 3130 in the panel certificates modulo 181. -/
noncomputable def e181x3130 : Entry :=
  ⟨((265,-770,2590),(-1610,-2135,-470),(2170,-1490,-665)),1,0,13⟩
/-- Rotation entry 3131 in the panel certificates modulo 181. -/
noncomputable def e181x3131 : Entry := ⟨((10,2530,985),(-830,-935,2410),(2585,-310,770)),1,0,100⟩
/-- Rotation entry 3132 in the panel certificates modulo 181. -/
noncomputable def e181x3132 : Entry := ⟨((935,-2110,1430),(2210,1430,665),(-1270,935,2210)),1,0,102⟩
/-- Rotation entry 3133 in the panel certificates modulo 181. -/
noncomputable def e181x3133 : Entry :=
  ⟨((290,1255,2390),(2105,-1610,590),(-1690,-1790,1145)),3,0,35⟩
/-- Rotation entry 3134 in the panel certificates modulo 181. -/
noncomputable def e181x3134 : Entry :=
  ⟨((1255,2390,-290),(-1790,1145,1690),(1610,-590,2105)),3,0,46⟩
/-- Rotation entry 3135 in the panel certificates modulo 181. -/
noncomputable def e181x3135 : Entry :=
  ⟨((-1810,-710,1895),(-1810,1705,-1090),(905,1990,1610)),3,0,53⟩
/-- Rotation entry 3136 in the panel certificates modulo 181. -/
noncomputable def e181x3136 : Entry := ⟨((-215,2450,1150),(2650,425,-410),(-550,1090,-2425)),3,0,83⟩
/-- Rotation entry 3137 in the panel certificates modulo 181. -/
noncomputable def e181x3137 : Entry := ⟨((1250,2215,950),(2375,-950,-910),(410,-1250,2375)),3,0,100⟩
/-- Rotation entry 3138 in the panel certificates modulo 181. -/
noncomputable def e181x3138 : Entry := ⟨((-765,2580,360),(-2520,-828,579),(-660,171,-2628)),0,6,166⟩
/-- Rotation entry 3139 in the panel certificates modulo 181. -/
noncomputable def e181x3139 : Entry := ⟨((775,250,2590),(2090,1550,-775),(1550,-2215,-250)),1,0,46⟩
/-- Rotation entry 3140 in the panel certificates modulo 181. -/
noncomputable def e181x3140 : Entry :=
  ⟨((-2270,1015,1090),(-1390,-730,-2215),(535,2410,-1130)),1,0,169⟩
/-- Rotation entry 3141 in the panel certificates modulo 181. -/
noncomputable def e181x3141 : Entry := ⟨((-2520,1008,-69),(960,2331,-1008),(315,960,2520)),0,6,100⟩
/-- Rotation entry 3142 in the panel certificates modulo 181. -/
noncomputable def e181x3142 : Entry := ⟨((360,765,2580),(2685,72,-396),(180,-2604,747)),0,6,171⟩
/-- Rotation entry 3143 in the panel certificates modulo 181. -/
noncomputable def e181x3143 : Entry := ⟨((1510,1495,1690),(-2210,1390,745),(455,1790,-1990)),1,0,62⟩
/-- Rotation entry 3144 in the panel certificates modulo 181. -/
noncomputable def e181x3144 : Entry := ⟨((315,960,2520),(960,2331,-1008),(-2520,1008,-69)),0,6,100⟩
/-- Rotation entry 3145 in the panel certificates modulo 181. -/
noncomputable def e181x3145 : Entry :=
  ⟨((-1810,1991,362),(-905,-362,-2534),(-1810,-1810,905)),1,6,0⟩
/-- Rotation entry 3146 in the panel certificates modulo 181. -/
noncomputable def e181x3146 : Entry := ⟨((1810,-905,1810),(1991,362,-1810),(362,2534,905)),1,4,0⟩
/-- Rotation entry 3147 in the panel certificates modulo 181. -/
noncomputable def e181x3147 : Entry := ⟨((1991,362,1810),(1810,-905,-1810),(362,2534,-905)),2,4,0⟩
/-- Rotation entry 3148 in the panel certificates modulo 181. -/
noncomputable def e181x3148 : Entry := ⟨((315,-2280,1440),(960,-1260,-2205),(2520,765,660)),0,0,61⟩
/-- Rotation entry 3149 in the panel certificates modulo 181. -/
noncomputable def e181x3149 : Entry :=
  ⟨((1260,1980,1365),(2340,-1365,-180),(-555,-1260,2340)),0,0,136⟩
/-- Rotation entry 3150 in the panel certificates modulo 181. -/
noncomputable def e181x3150 : Entry :=
  ⟨((-1690,-1790,1145),(2105,-1610,590),(290,1255,2390)),3,0,35⟩
/-- Rotation entry 3151 in the panel certificates modulo 181. -/
noncomputable def e181x3151 : Entry := ⟨((670,2615,-290),(-490,-170,-2665),(2585,-710,-430)),3,0,42⟩
/-- Rotation entry 3152 in the panel certificates modulo 181. -/
noncomputable def e181x3152 : Entry :=
  ⟨((-1250,-25,2410),(535,-2650,250),(-2350,-590,-1225)),3,0,158⟩
/-- Rotation entry 3153 in the panel certificates modulo 181. -/
noncomputable def e181x3153 : Entry :=
  ⟨((730,-1390,2215),(2410,-535,-1130),(1015,2270,1090)),3,0,171⟩
/-- Rotation entry 3154 in the panel certificates modulo 181. -/
noncomputable def e181x3154 : Entry := ⟨((2592,444,675),(285,1620,-2160),(-756,2133,1500)),0,4,17⟩
/-- Rotation entry 3155 in the panel certificates modulo 181. -/
noncomputable def e181x3155 : Entry := ⟨((2604,-72,765),(-180,-2685,360),(747,-396,-2580)),0,4,38⟩
/-- Rotation entry 3156 in the panel certificates modulo 181. -/
noncomputable def e181x3156 : Entry :=
  ⟨((-360,1605,2160),(-1467,-1944,1200),(2256,-1008,1125)),0,4,52⟩
/-- Rotation entry 3157 in the panel certificates modulo 181. -/
noncomputable def e181x3157 : Entry := ⟨((-2283,-756,1260),(1260,-2205,960),(756,1392,2205)),0,4,92⟩
/-- Rotation entry 3158 in the panel certificates modulo 181. -/
noncomputable def e181x3158 : Entry := ⟨((-2376,1068,765),(-900,-2475,660),(957,324,2520)),0,4,105⟩
/-- Rotation entry 3159 in the panel certificates modulo 181. -/
noncomputable def e181x3159 : Entry := ⟨((1200,675,2340),(396,-2628,555),(2403,96,-1260)),0,4,124⟩
/-- Rotation entry 3160 in the panel certificates modulo 181. -/
noncomputable def e181x3160 : Entry :=
  ⟨((-1836,-1152,1635),(1323,-2364,-180),(1500,675,2160)),0,4,128⟩
/-- Rotation entry 3161 in the panel certificates modulo 181. -/
noncomputable def e181x3161 : Entry := ⟨((2628,396,555),(675,-1200,-2340),(96,-2403,1260)),0,4,132⟩
/-- Rotation entry 3162 in the panel certificates modulo 181. -/
noncomputable def e181x3162 : Entry :=
  ⟨((-837,1416,2160),(-1584,1512,-1605),(-2040,-1755,360)),0,4,163⟩
/-- Rotation entry 3163 in the panel certificates modulo 181. -/
noncomputable def e181x3163 : Entry :=
  ⟨((1173,1836,1620),(-1836,1848,-765),(-1620,-765,2040)),0,4,166⟩
/-- Rotation entry 3164 in the panel certificates modulo 181. -/
noncomputable def e181x3164 : Entry := ⟨((-1810,-1810,905),(-1810,1991,362),(905,362,2534)),1,6,0⟩
/-- Rotation entry 3165 in the panel certificates modulo 181. -/
noncomputable def e181x3165 : Entry :=
  ⟨((-180,2340,-1365),(-2340,555,1260),(1365,1260,1980)),0,0,147⟩
/-- Rotation entry 3166 in the panel certificates modulo 181. -/
noncomputable def e181x3166 : Entry :=
  ⟨((-2170,-665,1490),(-1610,470,-2135),(-265,2590,770)),3,0,17⟩
/-- Rotation entry 3167 in the panel certificates modulo 181. -/
noncomputable def e181x3167 : Entry := ⟨((-2450,215,1150),(-1090,550,-2425),(425,2650,410)),3,0,92⟩
/-- Rotation entry 3168 in the panel certificates modulo 181. -/
noncomputable def e181x3168 : Entry :=
  ⟨((1895,-710,1810),(1610,1990,-905),(1090,-1705,-1810)),4,0,12⟩
/-- Rotation entry 3169 in the panel certificates modulo 181. -/
noncomputable def e181x3169 : Entry := ⟨((2615,670,-290),(710,-2585,430),(170,490,2665)),4,0,17⟩
/-- Rotation entry 3170 in the panel certificates modulo 181. -/
noncomputable def e181x3170 : Entry :=
  ⟨((-265,-770,2590),(1610,-2135,-470),(-2170,-1490,-665)),4,0,20⟩
/-- Rotation entry 3171 in the panel certificates modulo 181. -/
noncomputable def e181x3171 : Entry := ⟨((-1865,1970,110),(410,535,-2630),(1930,1790,665)),4,0,38⟩
/-- Rotation entry 3172 in the panel certificates modulo 181. -/
noncomputable def e181x3172 : Entry :=
  ⟨((-470,1610,2135),(-665,-2170,1490),(-2590,265,-770)),4,0,42⟩
/-- Rotation entry 3173 in the panel certificates modulo 181. -/
noncomputable def e181x3173 : Entry :=
  ⟨((1790,-665,1930),(-535,-2630,-410),(1970,-110,-1865)),4,0,52⟩
/-- Rotation entry 3174 in the panel certificates modulo 181. -/
noncomputable def e181x3174 : Entry := ⟨((905,-1610,1990),(-1810,1090,1705),(1810,1895,710)),4,0,53⟩
/-- Rotation entry 3175 in the panel certificates modulo 181. -/
noncomputable def e181x3175 : Entry := ⟨((1865,-410,1930),(110,-2630,-665),(1970,535,-1790)),4,0,65⟩
/-- Rotation entry 3176 in the panel certificates modulo 181. -/
noncomputable def e181x3176 : Entry := ⟨((2630,-110,-665),(-410,1865,-1930),(535,1970,1790)),4,0,74⟩
/-- Rotation entry 3177 in the panel certificates modulo 181. -/
noncomputable def e181x3177 : Entry :=
  ⟨((-1690,1495,1510),(-745,1390,-2210),(-1990,-1790,-455)),4,0,75⟩
/-- Rotation entry 3178 in the panel certificates modulo 181. -/
noncomputable def e181x3178 : Entry := ⟨((-215,-1150,2450),(550,-2425,-1090),(2650,410,425)),4,0,86⟩
/-- Rotation entry 3179 in the panel certificates modulo 181. -/
noncomputable def e181x3179 : Entry :=
  ⟨((2105,-290,1690),(1610,1255,-1790),(590,-2390,-1145)),4,0,92⟩
/-- Rotation entry 3180 in the panel certificates modulo 181. -/
noncomputable def e181x3180 : Entry :=
  ⟨((-2215,430,1510),(-1570,-590,-2135),(10,2615,-730)),4,0,102⟩
/-- Rotation entry 3181 in the panel certificates modulo 181. -/
noncomputable def e181x3181 : Entry :=
  ⟨((-1270,-1865,1510),(-2390,830,-985),(-215,1790,2030)),4,0,110⟩
/-- Rotation entry 3182 in the panel certificates modulo 181. -/
noncomputable def e181x3182 : Entry :=
  ⟨((2270,1390,535),(-1090,2215,-1130),(-1015,730,2410)),4,0,124⟩
/-- Rotation entry 3183 in the panel certificates modulo 181. -/
noncomputable def e181x3183 : Entry :=
  ⟨((-1225,2410,250),(-590,-25,-2650),(2350,1250,-535)),4,0,160⟩
/-- Rotation entry 3184 in the panel certificates modulo 181. -/
noncomputable def e181x3184 : Entry := ⟨((110,1705,2110),(2695,-310,110),(310,2090,-1705)),4,0,163⟩
/-- Rotation entry 3185 in the panel certificates modulo 181. -/
noncomputable def e181x3185 : Entry :=
  ⟨((2185,-70,1610),(1330,1610,-1735),(910,-2185,-1330)),4,0,169⟩
/-- Rotation entry 3186 in the panel certificates modulo 181. -/
noncomputable def e181x3186 : Entry :=
  ⟨((-535,-1250,2350),(-2650,25,-590),(-250,2410,1225)),4,0,171⟩
/-- Rotation entry 3187 in the panel certificates modulo 181. -/
noncomputable def e181x3187 : Entry :=
  ⟨((-1635,180,2160),(-1836,1323,-1500),(1152,2364,675)),0,4,35⟩
/-- Rotation entry 3188 in the panel certificates modulo 181. -/
noncomputable def e181x3188 : Entry := ⟨((0,2700,285),(-2172,171,-1620),(1629,228,-2160)),0,4,54⟩
/-- Rotation entry 3189 in the panel certificates modulo 181. -/
noncomputable def e181x3189 : Entry :=
  ⟨((-1851,1368,1440),(-1440,-2280,315),(-1368,549,-2280)),0,4,83⟩
/-- Rotation entry 3190 in the panel certificates modulo 181. -/
noncomputable def e181x3190 : Entry :=
  ⟨((2280,1260,-765),(612,-2091,-1620),(1341,-1188,2040)),0,4,100⟩
/-- Rotation entry 3191 in the panel certificates modulo 181. -/
noncomputable def e181x3191 : Entry := ⟨((2700,228,171),(0,-1629,2172),(-285,2160,1620)),0,6,13⟩
/-- Rotation entry 3192 in the panel certificates modulo 181. -/
noncomputable def e181x3192 : Entry :=
  ⟨((1635,180,2160),(1440,1932,-1251),(1620,-1899,-1068)),0,6,38⟩
/-- Rotation entry 3193 in the panel certificates modulo 181. -/
noncomputable def e181x3193 : Entry :=
  ⟨((-310,-1529,2222),(2090,-1550,-775),(-1705,-1622,-1354)),3,6,52⟩
/-- Rotation entry 3194 in the panel certificates modulo 181. -/
noncomputable def e181x3194 : Entry :=
  ⟨((-1810,-362,1991),(905,-2534,362),(-1810,-905,-1810)),3,6,0⟩
/-- Rotation entry 3195 in the panel certificates modulo 181. -/
noncomputable def e181x3195 : Entry := ⟨((2534,362,905),(362,1991,-1810),(905,-1810,-1810)),1,1,0⟩
/-- Rotation entry 3196 in the panel certificates modulo 181. -/
noncomputable def e181x3196 : Entry :=
  ⟨((-1991,362,1810),(-1810,-905,-1810),(-362,2534,-905)),3,1,0⟩
/-- Rotation entry 3197 in the panel certificates modulo 181. -/
noncomputable def e181x3197 : Entry := ⟨((-1810,-905,1810),(-1991,362,-1810),(-362,2534,905)),4,1,0⟩
/-- Rotation entry 3198 in the panel certificates modulo 181. -/
noncomputable def e181x3198 : Entry :=
  ⟨((2160,1440,795),(1620,-1635,-1440),(-285,1620,-2160)),0,0,16⟩
/-- Rotation entry 3199 in the panel certificates modulo 181. -/
noncomputable def e181x3199 : Entry :=
  ⟨((-315,-2280,1440),(-960,-1260,-2205),(-2520,765,660)),0,0,56⟩
/-- Rotation entry 3200 in the panel certificates modulo 181. -/
noncomputable def e181x3200 : Entry :=
  ⟨((-360,-1755,2040),(-2580,-360,-765),(-765,2040,1620)),0,0,164⟩
/-- Rotation entry 3201 in the panel certificates modulo 181. -/
noncomputable def e181x3201 : Entry := ⟨((1895,710,1810),(-1090,-1705,1810),(-1610,1990,905)),2,0,9⟩
/-- Rotation entry 3202 in the panel certificates modulo 181. -/
noncomputable def e181x3202 : Entry :=
  ⟨((-1705,-1090,1810),(-710,-1895,-1810),(-1990,1610,-905)),2,0,12⟩
/-- Rotation entry 3203 in the panel certificates modulo 181. -/
noncomputable def e181x3203 : Entry :=
  ⟨((-550,215,2650),(-2425,-1150,-410),(-1090,2450,-425)),2,0,13⟩
/-- Rotation entry 3204 in the panel certificates modulo 181. -/
noncomputable def e181x3204 : Entry :=
  ⟨((-1990,-1690,745),(-1790,1495,-1390),(-455,1510,2210)),2,0,17⟩
/-- Rotation entry 3205 in the panel certificates modulo 181. -/
noncomputable def e181x3205 : Entry :=
  ⟨((-290,1255,2390),(-2105,-1610,590),(1690,-1790,1145)),2,0,38⟩
/-- Rotation entry 3206 in the panel certificates modulo 181. -/
noncomputable def e181x3206 : Entry := ⟨((2090,1550,775),(775,250,-2590),(1550,-2215,250)),2,0,45⟩
/-- Rotation entry 3207 in the panel certificates modulo 181. -/
noncomputable def e181x3207 : Entry := ⟨((1490,2030,1015),(2030,-1735,490),(1015,490,-2470)),2,0,52⟩
/-- Rotation entry 3208 in the panel certificates modulo 181. -/
noncomputable def e181x3208 : Entry :=
  ⟨((1810,-710,1895),(1810,1705,-1090),(-905,1990,1610)),2,0,53⟩
/-- Rotation entry 3209 in the panel certificates modulo 181. -/
noncomputable def e181x3209 : Entry := ⟨((-1790,1990,455),(1495,1690,-1510),(1390,745,2210)),2,0,65⟩
/-- Rotation entry 3210 in the panel certificates modulo 181. -/
noncomputable def e181x3210 : Entry :=
  ⟨((-950,2215,1250),(-2375,-1250,410),(-910,950,-2375)),2,0,68⟩
/-- Rotation entry 3211 in the panel certificates modulo 181. -/
noncomputable def e181x3211 : Entry := ⟨((310,-770,2585),(2530,985,-10),(935,-2410,-830)),2,0,74⟩
/-- Rotation entry 3212 in the panel certificates modulo 181. -/
noncomputable def e181x3212 : Entry := ⟨((1510,2215,-430),(-2135,1570,590),(730,10,2615)),2,0,79⟩
/-- Rotation entry 3213 in the panel certificates modulo 181. -/
noncomputable def e181x3213 : Entry := ⟨((215,2450,1150),(-2650,425,-410),(550,1090,-2425)),2,0,82⟩
/-- Rotation entry 3214 in the panel certificates modulo 181. -/
noncomputable def e181x3214 : Entry :=
  ⟨((1255,-1790,1610),(290,-1690,-2105),(-2390,-1145,590)),2,0,86⟩
/-- Rotation entry 3215 in the panel certificates modulo 181. -/
noncomputable def e181x3215 : Entry := ⟨((2450,215,1150),(1090,550,-2425),(-425,2650,410)),2,0,89⟩
/-- Rotation entry 3216 in the panel certificates modulo 181. -/
noncomputable def e181x3216 : Entry :=
  ⟨((-430,-1510,2215),(2615,-730,10),(-590,-2135,-1570)),2,0,92⟩
/-- Rotation entry 3217 in the panel certificates modulo 181. -/
noncomputable def e181x3217 : Entry :=
  ⟨((-1250,2215,950),(-2375,-950,-910),(-410,-1250,2375)),2,0,97⟩
/-- Rotation entry 3218 in the panel certificates modulo 181. -/
noncomputable def e181x3218 : Entry :=
  ⟨((-1790,535,1970),(-665,-2630,110),(1930,-410,1865)),2,0,100⟩
/-- Rotation entry 3219 in the panel certificates modulo 181. -/
noncomputable def e181x3219 : Entry :=
  ⟨((-985,2030,1510),(-830,-1790,1865),(2390,215,1270)),2,0,104⟩
/-- Rotation entry 3220 in the panel certificates modulo 181. -/
noncomputable def e181x3220 : Entry :=
  ⟨((1865,-1270,1510),(830,2390,985),(-1790,-215,2030)),2,0,124⟩
/-- Rotation entry 3221 in the panel certificates modulo 181. -/
noncomputable def e181x3221 : Entry :=
  ⟨((-110,2695,-310),(-1705,-310,-2090),(-2110,110,1705)),2,0,160⟩
/-- Rotation entry 3222 in the panel certificates modulo 181. -/
noncomputable def e181x3222 : Entry :=
  ⟨((110,-1705,2110),(-2695,-310,-110),(310,-2090,-1705)),2,0,168⟩
/-- Rotation entry 3223 in the panel certificates modulo 181. -/
noncomputable def e181x3223 : Entry :=
  ⟨((-730,-1390,2215),(-2410,-535,-1130),(-1015,2270,1090)),2,0,178⟩
/-- Rotation entry 3224 in the panel certificates modulo 181. -/
noncomputable def e181x3224 : Entry :=
  ⟨((1620,-1440,1635),(1068,-1251,-2160),(1899,1932,-180)),0,1,20⟩
/-- Rotation entry 3225 in the panel certificates modulo 181. -/
noncomputable def e181x3225 : Entry :=
  ⟨((-144,-1467,2280),(-795,-2160,-1440),(2592,-744,-315)),0,1,28⟩
/-- Rotation entry 3226 in the panel certificates modulo 181. -/
noncomputable def e181x3226 : Entry :=
  ⟨((-1635,1620,1440),(-2124,-1557,-660),(432,-1524,2205)),0,1,31⟩
/-- Rotation entry 3227 in the panel certificates modulo 181. -/
noncomputable def e181x3227 : Entry := ⟨((180,-2685,360),(-2604,-72,765),(747,396,2580)),0,1,35⟩
/-- Rotation entry 3228 in the panel certificates modulo 181. -/
noncomputable def e181x3228 : Entry :=
  ⟨((2133,-756,1500),(-444,-2592,-675),(1620,285,-2160)),0,1,42⟩
/-- Rotation entry 3229 in the panel certificates modulo 181. -/
noncomputable def e181x3229 : Entry := ⟨((2628,-396,-555),(-96,-2403,1260),(675,1200,2340)),0,1,129⟩
/-- Rotation entry 3230 in the panel certificates modulo 181. -/
noncomputable def e181x3230 : Entry := ⟨((2327,1286,550),(586,73,-2650),(-1270,2390,-215)),2,1,105⟩
/-- Rotation entry 3231 in the panel certificates modulo 181. -/
noncomputable def e181x3231 : Entry := ⟨((938,2234,1225),(730,1015,-2410),(2441,-1162,250)),2,1,132⟩
/-- Rotation entry 3232 in the panel certificates modulo 181. -/
noncomputable def e181x3232 : Entry :=
  ⟨((1858,1369,1430),(1705,-110,-2110),(1006,-2342,935)),2,1,171⟩
/-- Rotation entry 3233 in the panel certificates modulo 181. -/
noncomputable def e181x3233 : Entry :=
  ⟨((-2205,1260,-960),(-1440,-2280,315),(-660,765,2520)),0,0,83⟩
/-- Rotation entry 3234 in the panel certificates modulo 181. -/
noncomputable def e181x3234 : Entry :=
  ⟨((-1810,1090,1705),(905,-1610,1990),(-1810,-1895,-710)),4,0,53⟩
/-- Rotation entry 3235 in the panel certificates modulo 181. -/
noncomputable def e181x3235 : Entry :=
  ⟨((-905,-1990,1610),(-1810,-710,-1895),(-1810,1705,1090)),4,0,54⟩
/-- Rotation entry 3236 in the panel certificates modulo 181. -/
noncomputable def e181x3236 : Entry :=
  ⟨((-590,2390,1145),(2105,-290,1690),(1610,1255,-1790)),4,0,92⟩
/-- Rotation entry 3237 in the panel certificates modulo 181. -/
noncomputable def e181x3237 : Entry :=
  ⟨((-2210,1430,665),(-935,-2110,1430),(-1270,-935,-2210)),4,0,95⟩
/-- Rotation entry 3238 in the panel certificates modulo 181. -/
noncomputable def e181x3238 : Entry :=
  ⟨((-1570,2215,10),(-2135,-1510,-730),(-590,-430,2615)),4,0,140⟩
/-- Rotation entry 3239 in the panel certificates modulo 181. -/
noncomputable def e181x3239 : Entry :=
  ⟨((-1225,-590,2350),(-2410,25,-1250),(250,-2650,-535)),4,0,151⟩
/-- Rotation entry 3240 in the panel certificates modulo 181. -/
noncomputable def e181x3240 : Entry :=
  ⟨((-70,2185,-1610),(-1610,-1330,-1735),(-2185,910,1330)),4,0,178⟩
/-- Rotation entry 3241 in the panel certificates modulo 181. -/
noncomputable def e181x3241 : Entry := ⟨((1620,1557,1524),(1440,660,-2205),(1635,-2124,432)),0,6,55⟩
/-- Rotation entry 3242 in the panel certificates modulo 181. -/
noncomputable def e181x3242 : Entry := ⟨((-660,2628,171),(765,360,-2580),(-2520,-579,-828)),0,6,162⟩
/-- Rotation entry 3243 in the panel certificates modulo 181. -/
noncomputable def e181x3243 : Entry :=
  ⟨((-775,250,2590),(-2090,1550,-775),(-1550,-2215,-250)),4,0,51⟩
/-- Rotation entry 3244 in the panel certificates modulo 181. -/
noncomputable def e181x3244 : Entry :=
  ⟨((-2215,1390,730),(-1090,-2270,1015),(-1130,-535,-2410)),4,0,165⟩
/-- Rotation entry 3245 in the panel certificates modulo 181. -/
noncomputable def e181x3245 : Entry :=
  ⟨((2270,1015,1090),(1390,-730,-2215),(-535,2410,-1130)),4,0,168⟩
/-- Rotation entry 3246 in the panel certificates modulo 181. -/
noncomputable def e181x3246 : Entry :=
  ⟨((-900,1584,2013),(-2475,12,-1116),(-660,-2205,1440)),0,6,68⟩
/-- Rotation entry 3247 in the panel certificates modulo 181. -/
noncomputable def e181x3247 : Entry := ⟨((2520,1008,-69),(-960,2331,-1008),(-315,960,2520)),0,6,97⟩
/-- Rotation entry 3248 in the panel certificates modulo 181. -/
noncomputable def e181x3248 : Entry :=
  ⟨((-2520,957,324),(-660,-900,-2475),(-765,-2376,1068)),0,6,104⟩
/-- Rotation entry 3249 in the panel certificates modulo 181. -/
noncomputable def e181x3249 : Entry := ⟨((-360,765,2580),(-2685,72,-396),(-180,-2604,747)),0,6,178⟩
/-- Rotation entry 3250 in the panel certificates modulo 181. -/
noncomputable def e181x3250 : Entry := ⟨((455,-2210,1510),(1790,1390,1495),(-1990,745,1690)),4,0,13⟩
/-- Rotation entry 3251 in the panel certificates modulo 181. -/
noncomputable def e181x3251 : Entry := ⟨((-550,2650,-215),(-2425,-410,1150),(1090,425,2450)),4,0,16⟩
/-- Rotation entry 3252 in the panel certificates modulo 181. -/
noncomputable def e181x3252 : Entry :=
  ⟨((1255,2390,290),(1610,-590,-2105),(1790,-1145,1690)),4,0,45⟩
/-- Rotation entry 3253 in the panel certificates modulo 181. -/
noncomputable def e181x3253 : Entry :=
  ⟨((-1510,1495,1690),(2210,1390,745),(-455,1790,-1990)),4,0,55⟩
/-- Rotation entry 3254 in the panel certificates modulo 181. -/
noncomputable def e181x3254 : Entry :=
  ⟨((-2630,110,665),(-535,-1970,-1790),(-410,1865,-1930)),4,0,74⟩
/-- Rotation entry 3255 in the panel certificates modulo 181. -/
noncomputable def e181x3255 : Entry := ⟨((-935,-2110,1430),(-2210,1430,665),(1270,935,2210)),4,0,95⟩
/-- Rotation entry 3256 in the panel certificates modulo 181. -/
noncomputable def e181x3256 : Entry := ⟨((-2615,170,710),(-290,-2665,-430),(670,-490,2585)),4,0,125⟩
/-- Rotation entry 3257 in the panel certificates modulo 181. -/
noncomputable def e181x3257 : Entry := ⟨((-315,-216,2688),(2520,-987,216),(-960,-2520,-315)),0,6,84⟩
/-- Rotation entry 3258 in the panel certificates modulo 181. -/
noncomputable def e181x3258 : Entry :=
  ⟨((-360,2256,1467),(2160,1125,-1200),(1605,-1008,1944)),0,6,129⟩
/-- Rotation entry 3259 in the panel certificates modulo 181. -/
noncomputable def e181x3259 : Entry := ⟨((180,2691,312),(1365,180,-2340),(-2340,312,-1341)),0,6,143⟩
/-- Rotation entry 3260 in the panel certificates modulo 181. -/
noncomputable def e181x3260 : Entry :=
  ⟨((665,2590,-470),(1490,-770,-2135),(2170,-265,1610)),4,0,129⟩
/-- Rotation entry 3261 in the panel certificates modulo 181. -/
noncomputable def e181x3261 : Entry :=
  ⟨((-2040,-360,1755),(-765,2580,-360),(1620,765,2040)),0,0,167⟩
/-- Rotation entry 3262 in the panel certificates modulo 181. -/
noncomputable def e181x3262 : Entry :=
  ⟨((-1255,2390,-290),(1790,1145,1690),(-1610,-590,2105)),2,0,51⟩
/-- Rotation entry 3263 in the panel certificates modulo 181. -/
noncomputable def e181x3263 : Entry :=
  ⟨((-2375,-1250,410),(950,-2215,-1250),(910,-950,2375)),2,0,68⟩
/-- Rotation entry 3264 in the panel certificates modulo 181. -/
noncomputable def e181x3264 : Entry := ⟨((-2615,10,-730),(430,2215,-1510),(-590,1570,2135)),2,0,70⟩
/-- Rotation entry 3265 in the panel certificates modulo 181. -/
noncomputable def e181x3265 : Entry :=
  ⟨((-1145,-590,2390),(1690,-2105,290),(-1790,-1610,-1255)),2,0,95⟩
/-- Rotation entry 3266 in the panel certificates modulo 181. -/
noncomputable def e181x3266 : Entry := ⟨((170,2615,-710),(-2665,290,430),(490,670,2585)),2,0,111⟩
/-- Rotation entry 3267 in the panel certificates modulo 181. -/
noncomputable def e181x3267 : Entry :=
  ⟨((-215,1270,2390),(-1790,-1865,830),(2030,-1510,985)),2,0,120⟩
/-- Rotation entry 3268 in the panel certificates modulo 181. -/
noncomputable def e181x3268 : Entry := ⟨((985,2410,770),(10,-830,2585),(-2530,935,310)),2,0,151⟩
/-- Rotation entry 3269 in the panel certificates modulo 181. -/
noncomputable def e181x3269 : Entry :=
  ⟨((-2695,-310,-110),(110,-1705,2110),(-310,2090,1705)),2,0,168⟩
/-- Rotation entry 3270 in the panel certificates modulo 181. -/
noncomputable def e181x3270 : Entry := ⟨((-10,2530,985),(830,-935,2410),(-2585,-310,770)),4,0,97⟩
/-- Rotation entry 3271 in the panel certificates modulo 181. -/
noncomputable def e181x3271 : Entry := ⟨((-2700,-171,228),(0,-2172,-1629),(-285,1620,-2160)),0,6,16⟩
/-- Rotation entry 3272 in the panel certificates modulo 181. -/
noncomputable def e181x3272 : Entry :=
  ⟨((-2580,-171,828),(-765,-660,-2520),(-360,2628,-579)),0,6,89⟩
/-- Rotation entry 3273 in the panel certificates modulo 181. -/
noncomputable def e181x3273 : Entry :=
  ⟨((-1605,1944,1008),(360,1467,-2256),(2160,1200,1125)),0,6,133⟩
/-- Rotation entry 3274 in the panel certificates modulo 181. -/
noncomputable def e181x3274 : Entry := ⟨((765,2580,360),(2520,-828,579),(660,171,-2628)),0,6,159⟩
/-- Rotation entry 3275 in the panel certificates modulo 181. -/
noncomputable def e181x3275 : Entry := ⟨((-2590,665,-470),(250,-842,-2569),(775,2494,-742)),2,6,125⟩
/-- Rotation entry 3276 in the panel certificates modulo 181. -/
noncomputable def e181x3276 : Entry :=
  ⟨((-2534,362,905),(-362,1991,-1810),(-905,-1810,-1810)),4,4,0⟩
/-- Rotation entry 3277 in the panel certificates modulo 181. -/
noncomputable def e181x3277 : Entry :=
  ⟨((-2160,1440,795),(-1620,-1635,-1440),(285,1620,-2160)),0,0,17⟩
/-- Rotation entry 3278 in the panel certificates modulo 181. -/
noncomputable def e181x3278 : Entry :=
  ⟨((1705,-1090,1810),(710,-1895,-1810),(1990,1610,-905)),3,0,9⟩
/-- Rotation entry 3279 in the panel certificates modulo 181. -/
noncomputable def e181x3279 : Entry := ⟨((1990,-1690,745),(1790,1495,-1390),(455,1510,2210)),3,0,16⟩
/-- Rotation entry 3280 in the panel certificates modulo 181. -/
noncomputable def e181x3280 : Entry :=
  ⟨((-1490,2030,1015),(-2030,-1735,490),(1015,-490,2470)),3,0,45⟩
/-- Rotation entry 3281 in the panel certificates modulo 181. -/
noncomputable def e181x3281 : Entry :=
  ⟨((-2090,1550,775),(-775,250,-2590),(-1550,-2215,250)),3,0,52⟩
/-- Rotation entry 3282 in the panel certificates modulo 181. -/
noncomputable def e181x3282 : Entry := ⟨((950,2215,1250),(2375,-1250,410),(910,950,-2375)),3,0,65⟩
/-- Rotation entry 3283 in the panel certificates modulo 181. -/
noncomputable def e181x3283 : Entry :=
  ⟨((1790,1990,455),(-1495,1690,-1510),(-1390,745,2210)),3,0,68⟩
/-- Rotation entry 3284 in the panel certificates modulo 181. -/
noncomputable def e181x3284 : Entry :=
  ⟨((-1255,-1790,1610),(-290,-1690,-2105),(2390,-1145,590)),3,0,79⟩
/-- Rotation entry 3285 in the panel certificates modulo 181. -/
noncomputable def e181x3285 : Entry := ⟨((-1510,2215,-430),(2135,1570,590),(-730,10,2615)),3,0,86⟩
/-- Rotation entry 3286 in the panel certificates modulo 181. -/
noncomputable def e181x3286 : Entry := ⟨((430,-1510,2215),(-2615,-730,10),(590,-2135,-1570)),3,0,89⟩
/-- Rotation entry 3287 in the panel certificates modulo 181. -/
noncomputable def e181x3287 : Entry := ⟨((1790,535,1970),(665,-2630,110),(-1930,-410,1865)),3,0,97⟩
/-- Rotation entry 3288 in the panel certificates modulo 181. -/
noncomputable def e181x3288 : Entry := ⟨((985,2030,1510),(830,-1790,1865),(-2390,215,1270)),3,0,105⟩
/-- Rotation entry 3289 in the panel certificates modulo 181. -/
noncomputable def e181x3289 : Entry :=
  ⟨((-1865,-1270,1510),(-830,2390,985),(1790,-215,2030)),3,0,125⟩
/-- Rotation entry 3290 in the panel certificates modulo 181. -/
noncomputable def e181x3290 : Entry := ⟨((110,2695,-310),(1705,-310,-2090),(2110,110,1705)),3,0,165⟩
/-- Rotation entry 3291 in the panel certificates modulo 181. -/
noncomputable def e181x3291 : Entry :=
  ⟨((-110,-1705,2110),(2695,-310,-110),(-310,-2090,-1705)),3,0,169⟩
/-- Rotation entry 3292 in the panel certificates modulo 181. -/
noncomputable def e181x3292 : Entry :=
  ⟨((-1620,-1440,1635),(-1068,-1251,-2160),(-1899,1932,-180)),0,4,13⟩
/-- Rotation entry 3293 in the panel certificates modulo 181. -/
noncomputable def e181x3293 : Entry :=
  ⟨((144,-1467,2280),(795,-2160,-1440),(-2592,-744,-315)),0,4,21⟩
/-- Rotation entry 3294 in the panel certificates modulo 181. -/
noncomputable def e181x3294 : Entry :=
  ⟨((-2133,-756,1500),(444,-2592,-675),(-1620,285,-2160)),0,4,31⟩
/-- Rotation entry 3295 in the panel certificates modulo 181. -/
noncomputable def e181x3295 : Entry := ⟨((-180,-2685,360),(2604,-72,765),(-747,396,2580)),0,4,38⟩
/-- Rotation entry 3296 in the panel certificates modulo 181. -/
noncomputable def e181x3296 : Entry :=
  ⟨((1635,1620,1440),(2124,-1557,-660),(-432,-1524,2205)),0,4,42⟩
/-- Rotation entry 3297 in the panel certificates modulo 181. -/
noncomputable def e181x3297 : Entry :=
  ⟨((-2628,-396,-555),(96,-2403,1260),(-675,1200,2340)),0,4,132⟩
/-- Rotation entry 3298 in the panel certificates modulo 181. -/
noncomputable def e181x3298 : Entry := ⟨((-2327,1286,550),(-586,73,-2650),(1270,2390,-215)),3,4,104⟩
/-- Rotation entry 3299 in the panel certificates modulo 181. -/
noncomputable def e181x3299 : Entry :=
  ⟨((-938,2234,1225),(-730,1015,-2410),(-2441,-1162,250)),3,4,129⟩
/-- Rotation entry 3300 in the panel certificates modulo 181. -/
noncomputable def e181x3300 : Entry :=
  ⟨((-1858,1369,1430),(-1705,-110,-2110),(-1006,-2342,935)),3,4,178⟩
/-- Rotation entry 3301 in the panel certificates modulo 181. -/
noncomputable def e181x3301 : Entry := ⟨((1810,-1810,905),(1810,1991,362),(-905,362,2534)),4,6,0⟩
/-- Rotation entry 3302 in the panel certificates modulo 181. -/
noncomputable def e181x3302 : Entry := ⟨((1810,-362,1991),(-905,-2534,362),(1810,-905,-1810)),2,6,0⟩
/-- Rotation entry 3303 in the panel certificates modulo 181. -/
noncomputable def e181x3303 : Entry :=
  ⟨((180,2340,-1365),(2340,555,1260),(-1365,1260,1980)),0,0,154⟩
/-- Rotation entry 3304 in the panel certificates modulo 181. -/
noncomputable def e181x3304 : Entry :=
  ⟨((-1895,-710,1810),(-1610,1990,-905),(-1090,-1705,-1810)),1,0,9⟩
/-- Rotation entry 3305 in the panel certificates modulo 181. -/
noncomputable def e181x3305 : Entry := ⟨((-2615,670,-290),(-710,-2585,430),(-170,490,2665)),1,0,16⟩
/-- Rotation entry 3306 in the panel certificates modulo 181. -/
noncomputable def e181x3306 : Entry := ⟨((470,1610,2135),(665,-2170,1490),(2590,265,-770)),1,0,31⟩
/-- Rotation entry 3307 in the panel certificates modulo 181. -/
noncomputable def e181x3307 : Entry :=
  ⟨((-1790,-665,1930),(535,-2630,-410),(-1970,-110,-1865)),1,0,45⟩
/-- Rotation entry 3308 in the panel certificates modulo 181. -/
noncomputable def e181x3308 : Entry :=
  ⟨((-905,-1610,1990),(1810,1090,1705),(-1810,1895,710)),1,0,53⟩
/-- Rotation entry 3309 in the panel certificates modulo 181. -/
noncomputable def e181x3309 : Entry :=
  ⟨((-1865,-410,1930),(-110,-2630,-665),(-1970,535,-1790)),1,0,68⟩
/-- Rotation entry 3310 in the panel certificates modulo 181. -/
noncomputable def e181x3310 : Entry :=
  ⟨((1690,1495,1510),(745,1390,-2210),(1990,-1790,-455)),1,0,74⟩
/-- Rotation entry 3311 in the panel certificates modulo 181. -/
noncomputable def e181x3311 : Entry :=
  ⟨((-2630,-110,-665),(410,1865,-1930),(-535,1970,1790)),1,0,75⟩
/-- Rotation entry 3312 in the panel certificates modulo 181. -/
noncomputable def e181x3312 : Entry :=
  ⟨((215,-1150,2450),(-550,-2425,-1090),(-2650,410,425)),1,0,79⟩
/-- Rotation entry 3313 in the panel certificates modulo 181. -/
noncomputable def e181x3313 : Entry :=
  ⟨((-2105,-290,1690),(-1610,1255,-1790),(-590,-2390,-1145)),1,0,89⟩
/-- Rotation entry 3314 in the panel certificates modulo 181. -/
noncomputable def e181x3314 : Entry := ⟨((2215,430,1510),(1570,-590,-2135),(-10,2615,-730)),1,0,95⟩
/-- Rotation entry 3315 in the panel certificates modulo 181. -/
noncomputable def e181x3315 : Entry := ⟨((1270,-1865,1510),(2390,830,-985),(215,1790,2030)),1,0,111⟩
/-- Rotation entry 3316 in the panel certificates modulo 181. -/
noncomputable def e181x3316 : Entry :=
  ⟨((-2270,1390,535),(1090,2215,-1130),(1015,730,2410)),1,0,125⟩
/-- Rotation entry 3317 in the panel certificates modulo 181. -/
noncomputable def e181x3317 : Entry :=
  ⟨((-110,1705,2110),(-2695,-310,110),(-310,2090,-1705)),1,0,162⟩
/-- Rotation entry 3318 in the panel certificates modulo 181. -/
noncomputable def e181x3318 : Entry := ⟨((1225,2410,250),(590,-25,-2650),(-2350,1250,-535)),1,0,165⟩
/-- Rotation entry 3319 in the panel certificates modulo 181. -/
noncomputable def e181x3319 : Entry :=
  ⟨((-2185,-70,1610),(-1330,1610,-1735),(-910,-2185,-1330)),1,0,168⟩
/-- Rotation entry 3320 in the panel certificates modulo 181. -/
noncomputable def e181x3320 : Entry := ⟨((535,-1250,2350),(2650,25,-590),(250,2410,1225)),1,0,178⟩
/-- Rotation entry 3321 in the panel certificates modulo 181. -/
noncomputable def e181x3321 : Entry := ⟨((2170,-665,1490),(1610,470,-2135),(265,2590,770)),2,0,16⟩
/-- Rotation entry 3322 in the panel certificates modulo 181. -/
noncomputable def e181x3322 : Entry :=
  ⟨((-670,2615,-290),(490,-170,-2665),(-2585,-710,-430)),2,0,31⟩
/-- Rotation entry 3323 in the panel certificates modulo 181. -/
noncomputable def e181x3323 : Entry := ⟨((-2604,-72,765),(180,-2685,360),(-747,-396,-2580)),0,1,35⟩
/-- Rotation entry 3324 in the panel certificates modulo 181. -/
noncomputable def e181x3324 : Entry := ⟨((1635,180,2160),(1836,1323,-1500),(-1152,2364,675)),0,1,38⟩
/-- Rotation entry 3325 in the panel certificates modulo 181. -/
noncomputable def e181x3325 : Entry :=
  ⟨((360,1605,2160),(1467,-1944,1200),(-2256,-1008,1125)),0,1,45⟩
/-- Rotation entry 3326 in the panel certificates modulo 181. -/
noncomputable def e181x3326 : Entry := ⟨((0,2700,285),(2172,171,-1620),(-1629,228,-2160)),0,1,54⟩
/-- Rotation entry 3327 in the panel certificates modulo 181. -/
noncomputable def e181x3327 : Entry := ⟨((1851,1368,1440),(1440,-2280,315),(1368,549,-2280)),0,1,82⟩
/-- Rotation entry 3328 in the panel certificates modulo 181. -/
noncomputable def e181x3328 : Entry :=
  ⟨((-2280,1260,-765),(-612,-2091,-1620),(-1341,-1188,2040)),0,1,97⟩
/-- Rotation entry 3329 in the panel certificates modulo 181. -/
noncomputable def e181x3329 : Entry := ⟨((2376,1068,765),(900,-2475,660),(-957,324,2520)),0,1,104⟩
/-- Rotation entry 3330 in the panel certificates modulo 181. -/
noncomputable def e181x3330 : Entry :=
  ⟨((-1200,675,2340),(-396,-2628,555),(-2403,96,-1260)),0,1,125⟩
/-- Rotation entry 3331 in the panel certificates modulo 181. -/
noncomputable def e181x3331 : Entry :=
  ⟨((-2628,396,555),(-675,-1200,-2340),(-96,-2403,1260)),0,1,129⟩
/-- Rotation entry 3332 in the panel certificates modulo 181. -/
noncomputable def e181x3332 : Entry := ⟨((-2700,228,171),(0,-1629,2172),(285,2160,1620)),0,6,20⟩
/-- Rotation entry 3333 in the panel certificates modulo 181. -/
noncomputable def e181x3333 : Entry :=
  ⟨((-1635,180,2160),(-1440,1932,-1251),(-1620,-1899,-1068)),0,6,35⟩
/-- Rotation entry 3334 in the panel certificates modulo 181. -/
noncomputable def e181x3334 : Entry :=
  ⟨((310,-1529,2222),(-2090,-1550,-775),(1705,-1622,-1354)),2,6,45⟩
/-- Rotation entry 3335 in the panel certificates modulo 181. -/
noncomputable def e181x3335 : Entry := ⟨((180,2685,360),(-2160,360,-1605),(-1635,-180,2160)),0,0,37⟩
/-- Rotation entry 3336 in the panel certificates modulo 181. -/
noncomputable def e181x3336 : Entry :=
  ⟨((-590,-1610,2105),(-1145,-1790,-1690),(-2390,1255,290)),2,0,6⟩
/-- Rotation entry 3337 in the panel certificates modulo 181. -/
noncomputable def e181x3337 : Entry :=
  ⟨((1690,-1790,1145),(-2105,-1610,590),(-290,1255,2390)),2,0,38⟩
/-- Rotation entry 3338 in the panel certificates modulo 181. -/
noncomputable def e181x3338 : Entry := ⟨((-2650,-250,535),(-590,1225,-2350),(25,2410,1250)),2,0,143⟩
/-- Rotation entry 3339 in the panel certificates modulo 181. -/
noncomputable def e181x3339 : Entry :=
  ⟨((1250,-25,2410),(-535,-2650,250),(2350,-590,-1225)),2,0,155⟩
/-- Rotation entry 3340 in the panel certificates modulo 181. -/
noncomputable def e181x3340 : Entry := ⟨((-2592,444,675),(-285,1620,-2160),(756,2133,1500)),0,1,16⟩
/-- Rotation entry 3341 in the panel certificates modulo 181. -/
noncomputable def e181x3341 : Entry :=
  ⟨((2283,-756,1260),(-1260,-2205,960),(-756,1392,2205)),0,1,89⟩
/-- Rotation entry 3342 in the panel certificates modulo 181. -/
noncomputable def e181x3342 : Entry :=
  ⟨((1836,-1152,1635),(-1323,-2364,-180),(-1500,675,2160)),0,1,133⟩
/-- Rotation entry 3343 in the panel certificates modulo 181. -/
noncomputable def e181x3343 : Entry :=
  ⟨((-1173,1836,1620),(1836,1848,-765),(1620,-765,2040)),0,1,159⟩
/-- Rotation entry 3344 in the panel certificates modulo 181. -/
noncomputable def e181x3344 : Entry :=
  ⟨((837,1416,2160),(1584,1512,-1605),(2040,-1755,360)),0,1,162⟩
/-- Rotation entry 3345 in the panel certificates modulo 181. -/
noncomputable def e181x3345 : Entry := ⟨((360,2523,936),(2040,360,-1755),(-1755,936,-1848)),0,6,167⟩
/-- Rotation entry 3346 in the panel certificates modulo 181. -/
noncomputable def e181x3346 : Entry := ⟨((2160,1440,-795),(1125,-336,2448),(-1200,2277,864)),0,6,15⟩
/-- Rotation entry 3347 in the panel certificates modulo 181. -/
noncomputable def e181x3347 : Entry := ⟨((-1705,214,-2102),(710,2602,-311),(-1990,745,1690)),4,6,13⟩
/-- Rotation entry 3348 in the panel certificates modulo 181. -/
noncomputable def e181x3348 : Entry :=
  ⟨((-2030,1015,1490),(-1735,-490,-2030),(490,2470,-1015)),2,0,7⟩
/-- Rotation entry 3349 in the panel certificates modulo 181. -/
noncomputable def e181x3349 : Entry := ⟨((-290,670,2615),(2665,490,170),(430,-2585,710)),2,0,25⟩
/-- Rotation entry 3350 in the panel certificates modulo 181. -/
noncomputable def e181x3350 : Entry :=
  ⟨((-2585,-710,-430),(490,-170,-2665),(-670,2615,-290)),2,0,31⟩
/-- Rotation entry 3351 in the panel certificates modulo 181. -/
noncomputable def e181x3351 : Entry := ⟨((-2650,425,-410),(215,2450,1150),(-550,-1090,2425)),2,0,82⟩
/-- Rotation entry 3352 in the panel certificates modulo 181. -/
noncomputable def e181x3352 : Entry :=
  ⟨((665,-910,2470),(2470,-665,-910),(-910,-2470,-665)),2,0,103⟩
/-- Rotation entry 3353 in the panel certificates modulo 181. -/
noncomputable def e181x3353 : Entry := ⟨((1510,730,2135),(2215,10,-1570),(-430,2615,-590)),2,0,137⟩
/-- Rotation entry 3354 in the panel certificates modulo 181. -/
noncomputable def e181x3354 : Entry :=
  ⟨((-730,2135,1510),(-2615,-590,-430),(10,1570,-2215)),2,0,152⟩
/-- Rotation entry 3355 in the panel certificates modulo 181. -/
noncomputable def e181x3355 : Entry := ⟨((1250,-25,2410),(-535,-2650,250),(-2350,590,1225)),2,0,155⟩
/-- Rotation entry 3356 in the panel certificates modulo 181. -/
noncomputable def e181x3356 : Entry := ⟨((-250,-1225,2410),(-2650,590,25),(535,2350,1250)),2,0,175⟩
/-- Rotation entry 3357 in the panel certificates modulo 181. -/
noncomputable def e181x3357 : Entry :=
  ⟨((-590,2105,1610),(1145,1690,-1790),(-2390,290,-1255)),4,0,7⟩
/-- Rotation entry 3358 in the panel certificates modulo 181. -/
noncomputable def e181x3358 : Entry :=
  ⟨((710,-1895,1810),(-1990,-1610,-905),(-1705,1090,1810)),4,0,9⟩
/-- Rotation entry 3359 in the panel certificates modulo 181. -/
noncomputable def e181x3359 : Entry :=
  ⟨((-425,-1090,2450),(-410,-2425,-1150),(2650,-550,215)),4,0,31⟩
/-- Rotation entry 3360 in the panel certificates modulo 181. -/
noncomputable def e181x3360 : Entry :=
  ⟨((905,1810,1810),(1990,-1705,710),(-1610,-1090,1895)),4,0,137⟩
/-- Rotation entry 3361 in the panel certificates modulo 181. -/
noncomputable def e181x3361 : Entry := ⟨((590,1225,2350),(2650,-250,-535),(-25,2410,-1250)),4,0,152⟩
/-- Rotation entry 3362 in the panel certificates modulo 181. -/
noncomputable def e181x3362 : Entry := ⟨((770,2410,985),(-310,-935,2530),(-2585,830,-10)),4,0,155⟩
/-- Rotation entry 3363 in the panel certificates modulo 181. -/
noncomputable def e181x3363 : Entry := ⟨((360,2685,-180),(-2580,396,747),(765,72,2604)),0,6,6⟩
/-- Rotation entry 3364 in the panel certificates modulo 181. -/
noncomputable def e181x3364 : Entry :=
  ⟨((-660,2124,-1557),(-1440,-1635,-1620),(-2205,432,1524)),0,6,25⟩
/-- Rotation entry 3365 in the panel certificates modulo 181. -/
noncomputable def e181x3365 : Entry :=
  ⟨((-1620,1899,1068),(1440,1932,-1251),(-1635,-180,-2160)),0,6,38⟩
/-- Rotation entry 3366 in the panel certificates modulo 181. -/
noncomputable def e181x3366 : Entry :=
  ⟨((-2090,-1550,-775),(310,-1529,2222),(-1705,1622,1354)),2,6,45⟩
/-- Rotation entry 3367 in the panel certificates modulo 181. -/
noncomputable def e181x3367 : Entry :=
  ⟨((-985,1526,-2018),(-2410,-1225,250),(-770,1882,1799)),2,6,159⟩
/-- Rotation entry 3368 in the panel certificates modulo 181. -/
noncomputable def e181x3368 : Entry := ⟨((2185,518,1526),(70,-2599,782),(-1610,590,2105)),4,6,45⟩
/-- Rotation entry 3369 in the panel certificates modulo 181. -/
noncomputable def e181x3369 : Entry := ⟨((-985,2530,10),(-2390,-934,887),(830,313,2566)),4,6,68⟩
/-- Rotation entry 3370 in the panel certificates modulo 181. -/
noncomputable def e181x3370 : Entry := ⟨((2534,362,-905),(905,-1810,1810),(362,1991,1810)),2,1,0⟩
/-- Rotation entry 3371 in the panel certificates modulo 181. -/
noncomputable def e181x3371 : Entry := ⟨((2534,-905,362),(-905,-1810,1810),(362,1810,1991)),3,2,0⟩
/-- Rotation entry 3372 in the panel certificates modulo 181. -/
noncomputable def e181x3372 : Entry := ⟨((1605,-360,-2160),(-2160,180,-1635),(360,2685,-180)),0,0,6⟩
/-- Rotation entry 3373 in the panel certificates modulo 181. -/
noncomputable def e181x3373 : Entry :=
  ⟨((1620,-1635,-1440),(2160,1440,795),(285,-1620,2160)),0,0,16⟩
/-- Rotation entry 3374 in the panel certificates modulo 181. -/
noncomputable def e181x3374 : Entry :=
  ⟨((-1440,315,-2280),(-2205,-960,1260),(660,-2520,-765)),0,0,77⟩
/-- Rotation entry 3375 in the panel certificates modulo 181. -/
noncomputable def e181x3375 : Entry :=
  ⟨((2280,315,-1440),(765,-2520,660),(-1260,-960,-2205)),0,0,93⟩
/-- Rotation entry 3376 in the panel certificates modulo 181. -/
noncomputable def e181x3376 : Entry :=
  ⟨((-1440,-660,-2205),(-2280,765,1260),(315,2520,-960)),0,0,101⟩
/-- Rotation entry 3377 in the panel certificates modulo 181. -/
noncomputable def e181x3377 : Entry := ⟨((660,2475,900),(-2475,900,-660),(900,660,-2475)),0,0,119⟩
/-- Rotation entry 3378 in the panel certificates modulo 181. -/
noncomputable def e181x3378 : Entry :=
  ⟨((1260,1980,-1365),(-2340,1365,-180),(-555,-1260,-2340)),0,0,158⟩
/-- Rotation entry 3379 in the panel certificates modulo 181. -/
noncomputable def e181x3379 : Entry :=
  ⟨((1620,2040,-765),(2040,-1755,-360),(-765,-360,-2580)),0,0,168⟩
/-- Rotation entry 3380 in the panel certificates modulo 181. -/
noncomputable def e181x3380 : Entry :=
  ⟨((2580,-360,765),(-765,-2040,1620),(360,-1755,-2040)),0,0,180⟩
/-- Rotation entry 3381 in the panel certificates modulo 181. -/
noncomputable def e181x3381 : Entry :=
  ⟨((-1145,-1690,-1790),(-590,2105,-1610),(2390,-290,-1255)),3,0,8⟩
/-- Rotation entry 3382 in the panel certificates modulo 181. -/
noncomputable def e181x3382 : Entry :=
  ⟨((1790,-665,-1930),(1970,-110,1865),(-535,-2630,410)),3,0,51⟩
/-- Rotation entry 3383 in the panel certificates modulo 181. -/
noncomputable def e181x3383 : Entry :=
  ⟨((935,-2210,-1270),(-2110,-1430,935),(-1430,665,-2210)),3,0,67⟩
/-- Rotation entry 3384 in the panel certificates modulo 181. -/
noncomputable def e181x3384 : Entry :=
  ⟨((-950,-910,-2375),(-2215,-950,1250),(1250,-2375,410)),3,0,74⟩
/-- Rotation entry 3385 in the panel certificates modulo 181. -/
noncomputable def e181x3385 : Entry :=
  ⟨((1990,1790,-455),(-745,1390,2210),(1690,-1495,1510)),3,0,81⟩
/-- Rotation entry 3386 in the panel certificates modulo 181. -/
noncomputable def e181x3386 : Entry :=
  ⟨((1250,2350,-535),(-2410,1225,-250),(-25,-590,-2650)),3,0,166⟩
/-- Rotation entry 3387 in the panel certificates modulo 181. -/
noncomputable def e181x3387 : Entry :=
  ⟨((1620,1635,1440),(-1557,2124,-660),(1524,432,-2205)),0,1,17⟩
/-- Rotation entry 3388 in the panel certificates modulo 181. -/
noncomputable def e181x3388 : Entry :=
  ⟨((1251,1068,-2160),(1440,1620,1635),(-1932,1899,-180)),0,1,22⟩
/-- Rotation entry 3389 in the panel certificates modulo 181. -/
noncomputable def e181x3389 : Entry :=
  ⟨((837,-1584,-2040),(1416,-1512,1755),(-2160,-1605,360)),0,1,30⟩
/-- Rotation entry 3390 in the panel certificates modulo 181. -/
noncomputable def e181x3390 : Entry :=
  ⟨((432,-1524,-2205),(1635,-1620,1440),(-2124,-1557,660)),0,1,32⟩
/-- Rotation entry 3391 in the panel certificates modulo 181. -/
noncomputable def e181x3391 : Entry := ⟨((2172,-1629,0),(-171,-228,2700),(-1620,-2160,-285)),0,1,34⟩
/-- Rotation entry 3392 in the panel certificates modulo 181. -/
noncomputable def e181x3392 : Entry :=
  ⟨((-963,-984,-2340),(-1116,2412,-555),(2280,765,-1260)),0,1,62⟩
/-- Rotation entry 3393 in the panel certificates modulo 181. -/
noncomputable def e181x3393 : Entry :=
  ⟨((2091,-612,-1620),(1188,-1341,2040),(-1260,-2280,-765)),0,1,85⟩
/-- Rotation entry 3394 in the panel certificates modulo 181. -/
noncomputable def e181x3394 : Entry :=
  ⟨((2283,-756,1260),(-1260,-2205,960),(756,-1392,-2205)),0,1,89⟩
/-- Rotation entry 3395 in the panel certificates modulo 181. -/
noncomputable def e181x3395 : Entry :=
  ⟨((315,-2280,-1440),(-2592,144,-795),(744,1467,-2160)),0,1,95⟩
/-- Rotation entry 3396 in the panel certificates modulo 181. -/
noncomputable def e181x3396 : Entry := ⟨((2475,-900,-660),(12,-1584,2205),(1116,2013,1440)),0,1,106⟩
/-- Rotation entry 3397 in the panel certificates modulo 181. -/
noncomputable def e181x3397 : Entry :=
  ⟨((-675,-1200,-2340),(-2628,396,555),(96,2403,-1260)),0,1,129⟩
/-- Rotation entry 3398 in the panel certificates modulo 181. -/
noncomputable def e181x3398 : Entry :=
  ⟨((-180,-1365,-2340),(1053,-2196,1200),(2496,828,-675)),0,1,150⟩
/-- Rotation entry 3399 in the panel certificates modulo 181. -/
noncomputable def e181x3399 : Entry := ⟨((1260,555,-2340),(-2403,396,-1200),(96,2628,675)),0,1,153⟩
/-- Rotation entry 3400 in the panel certificates modulo 181. -/
noncomputable def e181x3400 : Entry :=
  ⟨((2040,-1755,360),(-1584,-1512,1605),(-837,-1416,-2160)),0,1,162⟩
/-- Rotation entry 3401 in the panel certificates modulo 181. -/
noncomputable def e181x3401 : Entry :=
  ⟨((2523,-936,-360),(-936,-1848,-1755),(-360,-1755,2040)),0,1,164⟩
/-- Rotation entry 3402 in the panel certificates modulo 181. -/
noncomputable def e181x3402 : Entry := ⟨((-396,72,-2685),(-2580,-765,360),(-747,2604,180)),0,1,165⟩
/-- Rotation entry 3403 in the panel certificates modulo 181. -/
noncomputable def e181x3403 : Entry :=
  ⟨((1755,2040,360),(-1416,837,2160),(1512,-1584,1605)),0,1,176⟩
/-- Rotation entry 3404 in the panel certificates modulo 181. -/
noncomputable def e181x3404 : Entry := ⟨((2523,-936,360),(360,1755,2040),(-936,-1848,1755)),0,1,181⟩
/-- Rotation entry 3405 in the panel certificates modulo 181. -/
noncomputable def e181x3405 : Entry :=
  ⟨((1440,-795,-2160),(1620,2160,285),(1635,-1440,1620)),0,0,34⟩
/-- Rotation entry 3406 in the panel certificates modulo 181. -/
noncomputable def e181x3406 : Entry :=
  ⟨((1440,315,-2280),(2205,-960,1260),(-660,-2520,-765)),0,0,72⟩
/-- Rotation entry 3407 in the panel certificates modulo 181. -/
noncomputable def e181x3407 : Entry :=
  ⟨((-2205,660,-1440),(-960,-2520,315),(1260,-765,-2280)),0,0,74⟩
/-- Rotation entry 3408 in the panel certificates modulo 181. -/
noncomputable def e181x3408 : Entry :=
  ⟨((2205,660,-1440),(960,-2520,315),(-1260,-765,-2280)),0,0,75⟩
/-- Rotation entry 3409 in the panel certificates modulo 181. -/
noncomputable def e181x3409 : Entry :=
  ⟨((-2280,315,-1440),(-765,-2520,660),(1260,-960,-2205)),0,0,88⟩
/-- Rotation entry 3410 in the panel certificates modulo 181. -/
noncomputable def e181x3410 : Entry := ⟨((1440,-660,-2205),(2280,765,1260),(-315,2520,-960)),0,0,96⟩
/-- Rotation entry 3411 in the panel certificates modulo 181. -/
noncomputable def e181x3411 : Entry := ⟨((-2475,900,-660),(660,2475,900),(900,660,-2475)),0,0,119⟩
/-- Rotation entry 3412 in the panel certificates modulo 181. -/
noncomputable def e181x3412 : Entry :=
  ⟨((-1260,1980,-1365),(2340,1365,-180),(555,-1260,-2340)),0,0,155⟩
/-- Rotation entry 3413 in the panel certificates modulo 181. -/
noncomputable def e181x3413 : Entry :=
  ⟨((-1620,2040,-765),(-2040,-1755,-360),(765,-360,-2580)),0,0,169⟩
/-- Rotation entry 3414 in the panel certificates modulo 181. -/
noncomputable def e181x3414 : Entry :=
  ⟨((1790,1495,-1390),(1990,-1690,745),(-455,-1510,-2210)),3,0,16⟩
/-- Rotation entry 3415 in the panel certificates modulo 181. -/
noncomputable def e181x3415 : Entry :=
  ⟨((-1610,470,-2135),(-2170,-665,1490),(265,-2590,-770)),3,0,17⟩
/-- Rotation entry 3416 in the panel certificates modulo 181. -/
noncomputable def e181x3416 : Entry := ⟨((2665,-490,-170),(290,670,2615),(430,2585,-710)),3,0,24⟩
/-- Rotation entry 3417 in the panel certificates modulo 181. -/
noncomputable def e181x3417 : Entry := ⟨((775,1550,-2090),(2590,-250,775),(250,-2215,-1550)),3,0,30⟩
/-- Rotation entry 3418 in the panel certificates modulo 181. -/
noncomputable def e181x3418 : Entry :=
  ⟨((-425,-1090,-2450),(2650,-550,-215),(410,2425,-1150)),3,0,32⟩
/-- Rotation entry 3419 in the panel certificates modulo 181. -/
noncomputable def e181x3419 : Entry :=
  ⟨((1510,2210,-455),(-1495,1390,1790),(-1690,745,-1990)),3,0,40⟩
/-- Rotation entry 3420 in the panel certificates modulo 181. -/
noncomputable def e181x3420 : Entry := ⟨((-1865,110,-1970),(-410,2630,535),(1930,665,-1790)),3,0,43⟩
/-- Rotation entry 3421 in the panel certificates modulo 181. -/
noncomputable def e181x3421 : Entry :=
  ⟨((1690,290,-2105),(-1145,2390,-590),(1790,1255,1610)),3,0,60⟩
/-- Rotation entry 3422 in the panel certificates modulo 181. -/
noncomputable def e181x3422 : Entry :=
  ⟨((-590,-1570,-2135),(-2615,-10,730),(430,-2215,1510)),3,0,63⟩
/-- Rotation entry 3423 in the panel certificates modulo 181. -/
noncomputable def e181x3423 : Entry :=
  ⟨((-290,-1690,-2105),(-1255,-1790,1610),(-2390,1145,-590)),3,0,79⟩
/-- Rotation entry 3424 in the panel certificates modulo 181. -/
noncomputable def e181x3424 : Entry :=
  ⟨((2170,-265,-1610),(1490,-770,2135),(-665,-2590,-470)),3,0,111⟩
/-- Rotation entry 3425 in the panel certificates modulo 181. -/
noncomputable def e181x3425 : Entry :=
  ⟨((-1225,-590,-2350),(-2410,25,1250),(-250,2650,-535)),3,0,141⟩
/-- Rotation entry 3426 in the panel certificates modulo 181. -/
noncomputable def e181x3426 : Entry :=
  ⟨((-590,-430,-2615),(-1570,2215,-10),(2135,1510,-730)),3,0,154⟩
/-- Rotation entry 3427 in the panel certificates modulo 181. -/
noncomputable def e181x3427 : Entry :=
  ⟨((-2185,910,-1330),(-1610,-1330,1735),(70,-2185,-1610)),3,0,176⟩
/-- Rotation entry 3428 in the panel certificates modulo 181. -/
noncomputable def e181x3428 : Entry :=
  ⟨((2090,1705,-310),(-1705,2110,110),(-310,-110,-2695)),3,0,177⟩
/-- Rotation entry 3429 in the panel certificates modulo 181. -/
noncomputable def e181x3429 : Entry := ⟨((1629,2172,0),(-2160,1620,285),(-228,171,-2700)),0,1,25⟩
/-- Rotation entry 3430 in the panel certificates modulo 181. -/
noncomputable def e181x3430 : Entry :=
  ⟨((1851,1368,-1440),(1368,549,2280),(1440,-2280,-315)),0,1,76⟩
/-- Rotation entry 3431 in the panel certificates modulo 181. -/
noncomputable def e181x3431 : Entry := ⟨((-900,2475,-660),(2376,1068,765),(957,-324,-2520)),0,1,104⟩
/-- Rotation entry 3432 in the panel certificates modulo 181. -/
noncomputable def e181x3432 : Entry :=
  ⟨((2013,-1116,-1440),(-900,-2475,660),(1584,12,2205)),0,1,105⟩
/-- Rotation entry 3433 in the panel certificates modulo 181. -/
noncomputable def e181x3433 : Entry := ⟨((675,-1500,-2160),(444,-2133,1620),(2592,756,285)),0,1,134⟩
/-- Rotation entry 3434 in the panel certificates modulo 181. -/
noncomputable def e181x3434 : Entry :=
  ⟨((189,-1848,-1980),(-1848,-1539,1260),(-1980,1260,-1365)),0,1,146⟩
/-- Rotation entry 3435 in the panel certificates modulo 181. -/
noncomputable def e181x3435 : Entry :=
  ⟨((-2403,396,-1200),(-96,-2628,-675),(1260,555,-2340)),0,1,153⟩
/-- Rotation entry 3436 in the panel certificates modulo 181. -/
noncomputable def e181x3436 : Entry :=
  ⟨((1584,1512,-1605),(837,1416,2160),(-2040,1755,-360)),0,1,162⟩
/-- Rotation entry 3437 in the panel certificates modulo 181. -/
noncomputable def e181x3437 : Entry := ⟨((360,1755,-2040),(936,1848,1755),(2523,-936,-360)),0,1,164⟩
/-- Rotation entry 3438 in the panel certificates modulo 181. -/
noncomputable def e181x3438 : Entry :=
  ⟨((-1755,360,-2040),(-936,-2523,360),(-1848,936,1755)),0,1,172⟩
/-- Rotation entry 3439 in the panel certificates modulo 181. -/
noncomputable def e181x3439 : Entry :=
  ⟨((-360,-1755,-2040),(2523,-936,360),(936,1848,-1755)),0,1,181⟩
/-- Rotation entry 3440 in the panel certificates modulo 181. -/
noncomputable def e181x3440 : Entry := ⟨((2702,-14,-265),(250,-775,2590),(89,2602,770)),3,1,6⟩
/-- Rotation entry 3441 in the panel certificates modulo 181. -/
noncomputable def e181x3441 : Entry := ⟨((2482,626,-905),(151,2018,1810),(1090,-1705,1810)),3,1,12⟩
/-- Rotation entry 3442 in the panel certificates modulo 181. -/
noncomputable def e181x3442 : Entry :=
  ⟨((1150,-2425,-410),(-2089,-1202,1250),(-1298,-214,-2375)),3,1,28⟩
/-- Rotation entry 3443 in the panel certificates modulo 181. -/
noncomputable def e181x3443 : Entry := ⟨((2087,1666,-490),(490,170,2665),(-1666,2137,170)),3,1,42⟩
/-- Rotation entry 3444 in the panel certificates modulo 181. -/
noncomputable def e181x3444 : Entry := ⟨((905,362,-2534),(-1810,1991,-362),(1810,1810,905)),2,5,0⟩
/-- Rotation entry 3445 in the panel certificates modulo 181. -/
noncomputable def e181x3445 : Entry :=
  ⟨((-1440,-795,-2160),(-1620,2160,285),(-1635,-1440,1620)),0,0,39⟩
/-- Rotation entry 3446 in the panel certificates modulo 181. -/
noncomputable def e181x3446 : Entry := ⟨((-960,2520,315),(2205,660,1440),(1260,765,-2280)),0,0,81⟩
/-- Rotation entry 3447 in the panel certificates modulo 181. -/
noncomputable def e181x3447 : Entry := ⟨((960,2520,315),(-2205,660,1440),(-1260,765,-2280)),0,0,84⟩
/-- Rotation entry 3448 in the panel certificates modulo 181. -/
noncomputable def e181x3448 : Entry := ⟨((2475,900,-660),(-660,2475,900),(-900,660,-2475)),0,0,122⟩
/-- Rotation entry 3449 in the panel certificates modulo 181. -/
noncomputable def e181x3449 : Entry :=
  ⟨((-1980,-1260,-1365),(-1260,-555,2340),(-1365,2340,-180)),0,0,153⟩
/-- Rotation entry 3450 in the panel certificates modulo 181. -/
noncomputable def e181x3450 : Entry :=
  ⟨((-1145,-1690,-1790),(590,-2105,1610),(2390,-290,-1255)),3,0,8⟩
/-- Rotation entry 3451 in the panel certificates modulo 181. -/
noncomputable def e181x3451 : Entry := ⟨((1490,-665,-2170),(770,2590,-265),(2135,-470,1610)),3,0,25⟩
/-- Rotation entry 3452 in the panel certificates modulo 181. -/
noncomputable def e181x3452 : Entry := ⟨((410,2650,425),(2425,-550,1090),(1150,215,-2450)),3,0,57⟩
/-- Rotation entry 3453 in the panel certificates modulo 181. -/
noncomputable def e181x3453 : Entry :=
  ⟨((-1145,2390,-590),(-1690,-290,2105),(-1790,-1255,-1610)),3,0,60⟩
/-- Rotation entry 3454 in the panel certificates modulo 181. -/
noncomputable def e181x3454 : Entry := ⟨((-770,2585,310),(2410,830,-935),(-985,10,-2530)),3,0,69⟩
/-- Rotation entry 3455 in the panel certificates modulo 181. -/
noncomputable def e181x3455 : Entry :=
  ⟨((1510,-985,-2030),(1270,2390,-215),(-1865,830,-1790)),3,0,104⟩
/-- Rotation entry 3456 in the panel certificates modulo 181. -/
noncomputable def e181x3456 : Entry :=
  ⟨((-310,-935,-2530),(2585,-830,-10),(-770,-2410,985)),3,0,137⟩
/-- Rotation entry 3457 in the panel certificates modulo 181. -/
noncomputable def e181x3457 : Entry :=
  ⟨((-1705,2110,110),(2090,1705,-310),(-310,-110,-2695)),3,0,177⟩
/-- Rotation entry 3458 in the panel certificates modulo 181. -/
noncomputable def e181x3458 : Entry :=
  ⟨((-675,2592,-444),(-1500,-756,-2133),(2160,285,-1620)),0,5,28⟩
/-- Rotation entry 3459 in the panel certificates modulo 181. -/
noncomputable def e181x3459 : Entry :=
  ⟨((-315,-744,-2592),(-1440,-2160,795),(-2280,1467,-144)),0,5,31⟩
/-- Rotation entry 3460 in the panel certificates modulo 181. -/
noncomputable def e181x3460 : Entry :=
  ⟨((2160,1467,-744),(-1440,2280,315),(-795,-144,-2592)),0,5,76⟩
/-- Rotation entry 3461 in the panel certificates modulo 181. -/
noncomputable def e181x3461 : Entry :=
  ⟨((-900,2376,-957),(-660,765,2520),(-2475,-1068,-324)),0,5,83⟩
/-- Rotation entry 3462 in the panel certificates modulo 181. -/
noncomputable def e181x3462 : Entry :=
  ⟨((2205,1584,12),(-1440,2013,-1116),(660,-900,-2475)),0,5,105⟩
/-- Rotation entry 3463 in the panel certificates modulo 181. -/
noncomputable def e181x3463 : Entry :=
  ⟨((2160,1125,-1200),(1440,-336,2277),(795,-2448,-864)),0,5,129⟩
/-- Rotation entry 3464 in the panel certificates modulo 181. -/
noncomputable def e181x3464 : Entry :=
  ⟨((-2160,1125,-1200),(-1440,-336,2277),(-795,-2448,-864)),0,5,132⟩
/-- Rotation entry 3465 in the panel certificates modulo 181. -/
noncomputable def e181x3465 : Entry :=
  ⟨((-2340,675,-1200),(-1365,-828,2196),(180,2496,1053)),0,5,134⟩
/-- Rotation entry 3466 in the panel certificates modulo 181. -/
noncomputable def e181x3466 : Entry :=
  ⟨((-360,-936,-2523),(-1755,-1848,936),(-2040,1755,-360)),0,5,162⟩
/-- Rotation entry 3467 in the panel certificates modulo 181. -/
noncomputable def e181x3467 : Entry :=
  ⟨((1620,1173,-1836),(765,1836,1848),(2040,-1620,765)),0,5,178⟩
/-- Rotation entry 3468 in the panel certificates modulo 181. -/
noncomputable def e181x3468 : Entry :=
  ⟨((-360,-1755,-2040),(-2160,1416,-837),(1605,1512,-1584)),0,5,181⟩
/-- Rotation entry 3469 in the panel certificates modulo 181. -/
noncomputable def e181x3469 : Entry :=
  ⟨((-490,-2087,-1666),(-170,-1666,2137),(2665,-490,-170)),3,5,24⟩
/-- Rotation entry 3470 in the panel certificates modulo 181. -/
noncomputable def e181x3470 : Entry :=
  ⟨((-1610,1577,-1514),(-2135,-730,1510),(-470,-2086,-1673)),3,5,144⟩
/-- Rotation entry 3471 in the panel certificates modulo 181. -/
noncomputable def e181x3471 : Entry := ⟨((1810,-905,-1810),(905,2534,-362),(-1810,362,-1991)),2,6,0⟩
/-- Rotation entry 3472 in the panel certificates modulo 181. -/
noncomputable def e181x3472 : Entry :=
  ⟨((-1810,-905,-1810),(-905,2534,-362),(1810,362,-1991)),3,6,0⟩
/-- Rotation entry 3473 in the panel certificates modulo 181. -/
noncomputable def e181x3473 : Entry := ⟨((-905,362,-2534),(1810,1991,-362),(-1810,1810,905)),3,5,0⟩
/-- Rotation entry 3474 in the panel certificates modulo 181. -/
noncomputable def e181x3474 : Entry := ⟨((-180,2685,360),(2160,360,-1605),(-1635,180,-2160)),0,0,36⟩
/-- Rotation entry 3475 in the panel certificates modulo 181. -/
noncomputable def e181x3475 : Entry :=
  ⟨((1980,-1260,-1365),(1260,-555,2340),(1365,2340,-180)),0,0,148⟩
/-- Rotation entry 3476 in the panel certificates modulo 181. -/
noncomputable def e181x3476 : Entry :=
  ⟨((1145,-1690,-1790),(-590,-2105,1610),(-2390,-290,-1255)),2,0,1⟩
/-- Rotation entry 3477 in the panel certificates modulo 181. -/
noncomputable def e181x3477 : Entry :=
  ⟨((1610,470,-2135),(2170,-665,1490),(-265,-2590,-770)),2,0,16⟩
/-- Rotation entry 3478 in the panel certificates modulo 181. -/
noncomputable def e181x3478 : Entry :=
  ⟨((-1790,1495,-1390),(-1990,-1690,745),(455,-1510,-2210)),2,0,17⟩
/-- Rotation entry 3479 in the panel certificates modulo 181. -/
noncomputable def e181x3479 : Entry :=
  ⟨((-1490,-665,-2170),(-770,2590,-265),(-2135,-470,1610)),2,0,24⟩
/-- Rotation entry 3480 in the panel certificates modulo 181. -/
noncomputable def e181x3480 : Entry := ⟨((1865,110,-1970),(410,2630,535),(-1930,665,-1790)),2,0,30⟩
/-- Rotation entry 3481 in the panel certificates modulo 181. -/
noncomputable def e181x3481 : Entry :=
  ⟨((-1510,2210,-455),(1495,1390,1790),(1690,745,-1990)),2,0,33⟩
/-- Rotation entry 3482 in the panel certificates modulo 181. -/
noncomputable def e181x3482 : Entry :=
  ⟨((-775,1550,-2090),(-2590,-250,775),(-250,-2215,-1550)),2,0,43⟩
/-- Rotation entry 3483 in the panel certificates modulo 181. -/
noncomputable def e181x3483 : Entry :=
  ⟨((-1790,-665,-1930),(-1970,-110,1865),(535,-2630,410)),2,0,46⟩
/-- Rotation entry 3484 in the panel certificates modulo 181. -/
noncomputable def e181x3484 : Entry :=
  ⟨((1145,2390,-590),(1690,-290,2105),(1790,-1255,-1610)),2,0,57⟩
/-- Rotation entry 3485 in the panel certificates modulo 181. -/
noncomputable def e181x3485 : Entry :=
  ⟨((-410,2650,425),(-2425,-550,1090),(-1150,215,-2450)),2,0,60⟩
/-- Rotation entry 3486 in the panel certificates modulo 181. -/
noncomputable def e181x3486 : Entry := ⟨((770,2585,310),(-2410,830,-935),(985,10,-2530)),2,0,64⟩
/-- Rotation entry 3487 in the panel certificates modulo 181. -/
noncomputable def e181x3487 : Entry :=
  ⟨((290,-1690,-2105),(1255,-1790,1610),(2390,1145,-590)),2,0,86⟩
/-- Rotation entry 3488 in the panel certificates modulo 181. -/
noncomputable def e181x3488 : Entry :=
  ⟨((-1510,-985,-2030),(-1270,2390,-215),(1865,830,-1790)),2,0,105⟩
/-- Rotation entry 3489 in the panel certificates modulo 181. -/
noncomputable def e181x3489 : Entry := ⟨((310,-935,-2530),(-2585,-830,-10),(770,-2410,985)),2,0,136⟩
/-- Rotation entry 3490 in the panel certificates modulo 181. -/
noncomputable def e181x3490 : Entry := ⟨((1225,-590,-2350),(2410,25,1250),(250,2650,-535)),2,0,144⟩
/-- Rotation entry 3491 in the panel certificates modulo 181. -/
noncomputable def e181x3491 : Entry :=
  ⟨((1705,2110,110),(-2090,1705,-310),(310,-110,-2695)),2,0,172⟩
/-- Rotation entry 3492 in the panel certificates modulo 181. -/
noncomputable def e181x3492 : Entry :=
  ⟨((675,2592,-444),(1500,-756,-2133),(-2160,285,-1620)),0,5,21⟩
/-- Rotation entry 3493 in the panel certificates modulo 181. -/
noncomputable def e181x3493 : Entry := ⟨((315,-744,-2592),(1440,-2160,795),(2280,1467,-144)),0,5,42⟩
/-- Rotation entry 3494 in the panel certificates modulo 181. -/
noncomputable def e181x3494 : Entry := ⟨((-2160,1467,-744),(1440,2280,315),(795,-144,-2592)),0,5,73⟩
/-- Rotation entry 3495 in the panel certificates modulo 181. -/
noncomputable def e181x3495 : Entry := ⟨((900,2376,-957),(660,765,2520),(2475,-1068,-324)),0,5,82⟩
/-- Rotation entry 3496 in the panel certificates modulo 181. -/
noncomputable def e181x3496 : Entry :=
  ⟨((-2205,1584,12),(1440,2013,-1116),(-660,-900,-2475)),0,5,104⟩
/-- Rotation entry 3497 in the panel certificates modulo 181. -/
noncomputable def e181x3497 : Entry :=
  ⟨((2340,675,-1200),(1365,-828,2196),(-180,2496,1053)),0,5,127⟩
/-- Rotation entry 3498 in the panel certificates modulo 181. -/
noncomputable def e181x3498 : Entry :=
  ⟨((360,-936,-2523),(1755,-1848,936),(2040,1755,-360)),0,5,163⟩
/-- Rotation entry 3499 in the panel certificates modulo 181. -/
noncomputable def e181x3499 : Entry :=
  ⟨((-1620,1173,-1836),(-765,1836,1848),(-2040,-1620,765)),0,5,171⟩
/-- Rotation entry 3500 in the panel certificates modulo 181. -/
noncomputable def e181x3500 : Entry :=
  ⟨((360,-1755,-2040),(2160,1416,-837),(-1605,1512,-1584)),0,5,180⟩
/-- Rotation entry 3501 in the panel certificates modulo 181. -/
noncomputable def e181x3501 : Entry := ⟨((490,-2087,-1666),(170,-1666,2137),(2665,490,170)),2,5,25⟩
/-- Rotation entry 3502 in the panel certificates modulo 181. -/
noncomputable def e181x3502 : Entry :=
  ⟨((1610,1577,-1514),(2135,-730,1510),(470,-2086,-1673)),2,5,141⟩
/-- Rotation entry 3503 in the panel certificates modulo 181. -/
noncomputable def e181x3503 : Entry := ⟨((-2534,362,-905),(-905,-1810,1810),(-362,1991,1810)),3,4,0⟩
/-- Rotation entry 3504 in the panel certificates modulo 181. -/
noncomputable def e181x3504 : Entry :=
  ⟨((1145,-1690,-1790),(590,2105,-1610),(-2390,-290,-1255)),2,0,1⟩
/-- Rotation entry 3505 in the panel certificates modulo 181. -/
noncomputable def e181x3505 : Entry := ⟨((-2665,-490,-170),(-290,670,2615),(-430,2585,-710)),2,0,25⟩
/-- Rotation entry 3506 in the panel certificates modulo 181. -/
noncomputable def e181x3506 : Entry :=
  ⟨((425,-1090,-2450),(-2650,-550,-215),(-410,2425,-1150)),2,0,41⟩
/-- Rotation entry 3507 in the panel certificates modulo 181. -/
noncomputable def e181x3507 : Entry :=
  ⟨((-1690,290,-2105),(1145,2390,-590),(-1790,1255,1610)),2,0,57⟩
/-- Rotation entry 3508 in the panel certificates modulo 181. -/
noncomputable def e181x3508 : Entry := ⟨((590,-1570,-2135),(2615,-10,730),(-430,-2215,1510)),2,0,70⟩
/-- Rotation entry 3509 in the panel certificates modulo 181. -/
noncomputable def e181x3509 : Entry :=
  ⟨((-1990,1790,-455),(745,1390,2210),(-1690,-1495,1510)),2,0,84⟩
/-- Rotation entry 3510 in the panel certificates modulo 181. -/
noncomputable def e181x3510 : Entry :=
  ⟨((-2170,-265,-1610),(-1490,-770,2135),(665,-2590,-470)),2,0,110⟩
/-- Rotation entry 3511 in the panel certificates modulo 181. -/
noncomputable def e181x3511 : Entry :=
  ⟨((590,-430,-2615),(1570,2215,-10),(-2135,1510,-730)),2,0,147⟩
/-- Rotation entry 3512 in the panel certificates modulo 181. -/
noncomputable def e181x3512 : Entry :=
  ⟨((-1250,2350,-535),(2410,1225,-250),(25,-590,-2650)),2,0,159⟩
/-- Rotation entry 3513 in the panel certificates modulo 181. -/
noncomputable def e181x3513 : Entry :=
  ⟨((-2090,1705,-310),(1705,2110,110),(310,-110,-2695)),2,0,172⟩
/-- Rotation entry 3514 in the panel certificates modulo 181. -/
noncomputable def e181x3514 : Entry :=
  ⟨((2185,910,-1330),(1610,-1330,1735),(-70,-2185,-1610)),2,0,173⟩
/-- Rotation entry 3515 in the panel certificates modulo 181. -/
noncomputable def e181x3515 : Entry := ⟨((-1629,2172,0),(2160,1620,285),(228,171,-2700)),0,4,24⟩
/-- Rotation entry 3516 in the panel certificates modulo 181. -/
noncomputable def e181x3516 : Entry :=
  ⟨((-1851,1368,-1440),(-1368,549,2280),(-1440,-2280,-315)),0,4,73⟩
/-- Rotation entry 3517 in the panel certificates modulo 181. -/
noncomputable def e181x3517 : Entry :=
  ⟨((-315,-2280,-1440),(2592,144,-795),(-744,1467,-2160)),0,4,102⟩
/-- Rotation entry 3518 in the panel certificates modulo 181. -/
noncomputable def e181x3518 : Entry :=
  ⟨((-2475,-900,-660),(-12,-1584,2205),(-1116,2013,1440)),0,4,103⟩
/-- Rotation entry 3519 in the panel certificates modulo 181. -/
noncomputable def e181x3519 : Entry :=
  ⟨((-2013,-1116,-1440),(900,-2475,660),(-1584,12,2205)),0,4,104⟩
/-- Rotation entry 3520 in the panel certificates modulo 181. -/
noncomputable def e181x3520 : Entry :=
  ⟨((900,2475,-660),(-2376,1068,765),(-957,-324,-2520)),0,4,105⟩
/-- Rotation entry 3521 in the panel certificates modulo 181. -/
noncomputable def e181x3521 : Entry :=
  ⟨((-675,-1500,-2160),(-444,-2133,1620),(-2592,756,285)),0,4,127⟩
/-- Rotation entry 3522 in the panel certificates modulo 181. -/
noncomputable def e181x3522 : Entry := ⟨((675,-1200,-2340),(2628,396,555),(-96,2403,-1260)),0,4,132⟩
/-- Rotation entry 3523 in the panel certificates modulo 181. -/
noncomputable def e181x3523 : Entry :=
  ⟨((-189,-1848,-1980),(1848,-1539,1260),(1980,1260,-1365)),0,4,139⟩
/-- Rotation entry 3524 in the panel certificates modulo 181. -/
noncomputable def e181x3524 : Entry :=
  ⟨((2403,396,-1200),(96,-2628,-675),(-1260,555,-2340)),0,4,148⟩
/-- Rotation entry 3525 in the panel certificates modulo 181. -/
noncomputable def e181x3525 : Entry :=
  ⟨((180,-1365,-2340),(-1053,-2196,1200),(-2496,828,-675)),0,4,151⟩
/-- Rotation entry 3526 in the panel certificates modulo 181. -/
noncomputable def e181x3526 : Entry := ⟨((396,72,-2685),(2580,-765,360),(747,2604,180)),0,4,160⟩
/-- Rotation entry 3527 in the panel certificates modulo 181. -/
noncomputable def e181x3527 : Entry :=
  ⟨((-360,1755,-2040),(-936,1848,1755),(-2523,-936,-360)),0,4,161⟩
/-- Rotation entry 3528 in the panel certificates modulo 181. -/
noncomputable def e181x3528 : Entry :=
  ⟨((-1584,1512,-1605),(-837,1416,2160),(2040,1755,-360)),0,4,163⟩
/-- Rotation entry 3529 in the panel certificates modulo 181. -/
noncomputable def e181x3529 : Entry := ⟨((1755,360,-2040),(936,-2523,360),(1848,936,1755)),0,4,177⟩
/-- Rotation entry 3530 in the panel certificates modulo 181. -/
noncomputable def e181x3530 : Entry :=
  ⟨((360,-1755,-2040),(-2523,-936,360),(-936,1848,-1755)),0,4,180⟩
/-- Rotation entry 3531 in the panel certificates modulo 181. -/
noncomputable def e181x3531 : Entry := ⟨((-2702,-14,-265),(-250,-775,2590),(-89,2602,770)),2,4,3⟩
/-- Rotation entry 3532 in the panel certificates modulo 181. -/
noncomputable def e181x3532 : Entry :=
  ⟨((-2482,626,-905),(-151,2018,1810),(-1090,-1705,1810)),2,4,9⟩
/-- Rotation entry 3533 in the panel certificates modulo 181. -/
noncomputable def e181x3533 : Entry :=
  ⟨((-1150,-2425,-410),(2089,-1202,1250),(1298,-214,-2375)),2,4,21⟩
/-- Rotation entry 3534 in the panel certificates modulo 181. -/
noncomputable def e181x3534 : Entry := ⟨((-2087,1666,-490),(-490,170,2665),(1666,2137,170)),2,4,31⟩
/-- Rotation entry 3535 in the panel certificates modulo 181. -/
noncomputable def e181x3535 : Entry := ⟨((-2534,-905,362),(905,-1810,1810),(-362,1810,1991)),2,3,0⟩
/-- Rotation entry 3536 in the panel certificates modulo 181. -/
noncomputable def e181x3536 : Entry :=
  ⟨((-1605,-360,-2160),(2160,180,-1635),(-360,2685,-180)),0,0,3⟩
/-- Rotation entry 3537 in the panel certificates modulo 181. -/
noncomputable def e181x3537 : Entry :=
  ⟨((-1620,-1635,-1440),(-2160,1440,795),(-285,-1620,2160)),0,0,17⟩
/-- Rotation entry 3538 in the panel certificates modulo 181. -/
noncomputable def e181x3538 : Entry := ⟨((-660,2475,900),(2475,900,-660),(-900,660,-2475)),0,0,122⟩
/-- Rotation entry 3539 in the panel certificates modulo 181. -/
noncomputable def e181x3539 : Entry :=
  ⟨((-2580,-360,765),(765,-2040,1620),(-360,-1755,-2040)),0,0,181⟩
/-- Rotation entry 3540 in the panel certificates modulo 181. -/
noncomputable def e181x3540 : Entry :=
  ⟨((-935,-2210,-1270),(2110,-1430,935),(1430,665,-2210)),2,0,66⟩
/-- Rotation entry 3541 in the panel certificates modulo 181. -/
noncomputable def e181x3541 : Entry :=
  ⟨((950,-910,-2375),(2215,-950,1250),(-1250,-2375,410)),2,0,75⟩
/-- Rotation entry 3542 in the panel certificates modulo 181. -/
noncomputable def e181x3542 : Entry :=
  ⟨((-1620,1635,1440),(1557,2124,-660),(-1524,432,-2205)),0,4,16⟩
/-- Rotation entry 3543 in the panel certificates modulo 181. -/
noncomputable def e181x3543 : Entry :=
  ⟨((-1251,1068,-2160),(-1440,1620,1635),(1932,1899,-180)),0,4,27⟩
/-- Rotation entry 3544 in the panel certificates modulo 181. -/
noncomputable def e181x3544 : Entry := ⟨((-2172,-1629,0),(171,-228,2700),(1620,-2160,-285)),0,4,39⟩
/-- Rotation entry 3545 in the panel certificates modulo 181. -/
noncomputable def e181x3545 : Entry :=
  ⟨((-432,-1524,-2205),(-1635,-1620,1440),(2124,-1557,660)),0,4,41⟩
/-- Rotation entry 3546 in the panel certificates modulo 181. -/
noncomputable def e181x3546 : Entry :=
  ⟨((-837,-1584,-2040),(-1416,-1512,1755),(2160,-1605,360)),0,4,43⟩
/-- Rotation entry 3547 in the panel certificates modulo 181. -/
noncomputable def e181x3547 : Entry :=
  ⟨((963,-984,-2340),(1116,2412,-555),(-2280,765,-1260)),0,4,55⟩
/-- Rotation entry 3548 in the panel certificates modulo 181. -/
noncomputable def e181x3548 : Entry :=
  ⟨((-2091,-612,-1620),(-1188,-1341,2040),(1260,-2280,-765)),0,4,80⟩
/-- Rotation entry 3549 in the panel certificates modulo 181. -/
noncomputable def e181x3549 : Entry :=
  ⟨((-2283,-756,1260),(1260,-2205,960),(-756,-1392,-2205)),0,4,92⟩
/-- Rotation entry 3550 in the panel certificates modulo 181. -/
noncomputable def e181x3550 : Entry := ⟨((-1260,555,-2340),(2403,396,-1200),(-96,2628,675)),0,4,148⟩
/-- Rotation entry 3551 in the panel certificates modulo 181. -/
noncomputable def e181x3551 : Entry :=
  ⟨((-2523,-936,-360),(936,-1848,-1755),(360,-1755,2040)),0,4,161⟩
/-- Rotation entry 3552 in the panel certificates modulo 181. -/
noncomputable def e181x3552 : Entry :=
  ⟨((-2040,-1755,360),(1584,-1512,1605),(837,-1416,-2160)),0,4,163⟩
/-- Rotation entry 3553 in the panel certificates modulo 181. -/
noncomputable def e181x3553 : Entry :=
  ⟨((-1755,2040,360),(1416,837,2160),(-1512,-1584,1605)),0,4,173⟩
/-- Rotation entry 3554 in the panel certificates modulo 181. -/
noncomputable def e181x3554 : Entry :=
  ⟨((-2523,-936,360),(-360,1755,2040),(936,-1848,1755)),0,4,180⟩
/-- Rotation entry 3555 in the panel certificates modulo 181. -/
noncomputable def e181x3555 : Entry := ⟨((362,1810,-1991),(905,1810,1810),(2534,-905,-362)),4,3,0⟩
/-- Rotation entry 3556 in the panel certificates modulo 181. -/
noncomputable def e181x3556 : Entry :=
  ⟨((2110,935,-1430),(-935,-1270,-2210),(-1430,2210,-665)),3,0,88⟩
/-- Rotation entry 3557 in the panel certificates modulo 181. -/
noncomputable def e181x3557 : Entry := ⟨((2170,1610,265),(-665,470,2590),(-1490,2135,-770)),3,0,128⟩
/-- Rotation entry 3558 in the panel certificates modulo 181. -/
noncomputable def e181x3558 : Entry := ⟨((10,2585,-830),(985,770,2410),(2530,-310,-935)),3,0,145⟩
/-- Rotation entry 3559 in the panel certificates modulo 181. -/
noncomputable def e181x3559 : Entry :=
  ⟨((2013,-900,-1584),(1440,-660,2205),(-1116,-2475,-12)),0,3,62⟩
/-- Rotation entry 3560 in the panel certificates modulo 181. -/
noncomputable def e181x3560 : Entry :=
  ⟨((756,-1260,-2283),(-2205,960,-1260),(1392,2205,-756)),0,3,72⟩
/-- Rotation entry 3561 in the panel certificates modulo 181. -/
noncomputable def e181x3561 : Entry := ⟨((2160,-1629,-228),(285,0,2700),(1620,2172,-171)),0,6,10⟩
/-- Rotation entry 3562 in the panel certificates modulo 181. -/
noncomputable def e181x3562 : Entry :=
  ⟨((1755,1512,-1416),(-2040,1584,-837),(360,1605,2160)),0,6,45⟩
/-- Rotation entry 3563 in the panel certificates modulo 181. -/
noncomputable def e181x3563 : Entry :=
  ⟨((2280,1341,612),(-1260,1188,2091),(765,-2040,1620)),0,6,181⟩
/-- Rotation entry 3564 in the panel certificates modulo 181. -/
noncomputable def e181x3564 : Entry :=
  ⟨((1706,-2030,-583),(-1610,-1735,1330),(1367,490,2294)),3,3,175⟩
/-- Rotation entry 3565 in the panel certificates modulo 181. -/
noncomputable def e181x3565 : Entry :=
  ⟨((2110,-1430,935),(-935,-2210,-1270),(-1430,-665,2210)),2,0,66⟩
/-- Rotation entry 3566 in the panel certificates modulo 181. -/
noncomputable def e181x3566 : Entry :=
  ⟨((1250,410,-2375),(-2215,1250,-950),(-950,-2375,-910)),2,0,80⟩
/-- Rotation entry 3567 in the panel certificates modulo 181. -/
noncomputable def e181x3567 : Entry := ⟨((2170,265,1610),(-665,2590,470),(-1490,-770,2135)),2,0,110⟩
/-- Rotation entry 3568 in the panel certificates modulo 181. -/
noncomputable def e181x3568 : Entry := ⟨((10,-830,2585),(985,2410,770),(2530,-935,-310)),2,0,151⟩
/-- Rotation entry 3569 in the panel certificates modulo 181. -/
noncomputable def e181x3569 : Entry :=
  ⟨((756,-2283,-1260),(-2205,-1260,960),(1392,-756,2205)),0,4,82⟩
/-- Rotation entry 3570 in the panel certificates modulo 181. -/
noncomputable def e181x3570 : Entry :=
  ⟨((2013,-1584,-900),(1440,2205,-660),(-1116,-12,-2475)),0,4,97⟩
/-- Rotation entry 3571 in the panel certificates modulo 181. -/
noncomputable def e181x3571 : Entry := ⟨((2160,-228,-1629),(285,2700,0),(1620,-171,2172)),0,5,9⟩
/-- Rotation entry 3572 in the panel certificates modulo 181. -/
noncomputable def e181x3572 : Entry :=
  ⟨((1755,-1416,1512),(-2040,-837,1584),(360,2160,1605)),0,5,47⟩
/-- Rotation entry 3573 in the panel certificates modulo 181. -/
noncomputable def e181x3573 : Entry :=
  ⟨((2280,612,1341),(-1260,2091,1188),(765,1620,-2040)),0,5,160⟩
/-- Rotation entry 3574 in the panel certificates modulo 181. -/
noncomputable def e181x3574 : Entry :=
  ⟨((1558,-1319,1790),(-194,-2258,-1495),(2215,730,-1390)),2,4,164⟩
/-- Rotation entry 3575 in the panel certificates modulo 181. -/
noncomputable def e181x3575 : Entry :=
  ⟨((-362,-1991,1810),(-905,1810,1810),(-2534,-362,-905)),1,1,0⟩
/-- Rotation entry 3576 in the panel certificates modulo 181. -/
noncomputable def e181x3576 : Entry :=
  ⟨((-2110,935,-1430),(935,-1270,-2210),(1430,2210,-665)),2,0,93⟩
/-- Rotation entry 3577 in the panel certificates modulo 181. -/
noncomputable def e181x3577 : Entry := ⟨((-2170,1610,265),(665,470,2590),(1490,2135,-770)),2,0,133⟩
/-- Rotation entry 3578 in the panel certificates modulo 181. -/
noncomputable def e181x3578 : Entry := ⟨((-10,2585,-830),(-985,770,2410),(-2530,-310,-935)),2,0,140⟩
/-- Rotation entry 3579 in the panel certificates modulo 181. -/
noncomputable def e181x3579 : Entry :=
  ⟨((-2013,-900,-1584),(-1440,-660,2205),(1116,-2475,-12)),0,2,55⟩
/-- Rotation entry 3580 in the panel certificates modulo 181. -/
noncomputable def e181x3580 : Entry :=
  ⟨((-756,-1260,-2283),(2205,960,-1260),(-1392,2205,-756)),0,2,77⟩
/-- Rotation entry 3581 in the panel certificates modulo 181. -/
noncomputable def e181x3581 : Entry := ⟨((-2160,-1629,-228),(-285,0,2700),(-1620,2172,-171)),0,6,11⟩
/-- Rotation entry 3582 in the panel certificates modulo 181. -/
noncomputable def e181x3582 : Entry :=
  ⟨((-1755,1512,-1416),(2040,1584,-837),(-360,1605,2160)),0,6,52⟩
/-- Rotation entry 3583 in the panel certificates modulo 181. -/
noncomputable def e181x3583 : Entry :=
  ⟨((-2280,1341,612),(1260,1188,2091),(-765,-2040,1620)),0,6,180⟩
/-- Rotation entry 3584 in the panel certificates modulo 181. -/
noncomputable def e181x3584 : Entry :=
  ⟨((-1706,-2030,-583),(1610,-1735,1330),(-1367,490,2294)),2,2,174⟩
/-- Rotation entry 3585 in the panel certificates modulo 181. -/
noncomputable def e181x3585 : Entry :=
  ⟨((-2110,-1430,935),(935,-2210,-1270),(1430,-665,2210)),3,0,67⟩
/-- Rotation entry 3586 in the panel certificates modulo 181. -/
noncomputable def e181x3586 : Entry :=
  ⟨((-1250,410,-2375),(2215,1250,-950),(950,-2375,-910)),3,0,85⟩
/-- Rotation entry 3587 in the panel certificates modulo 181. -/
noncomputable def e181x3587 : Entry := ⟨((-2170,265,1610),(665,2590,470),(1490,-770,2135)),3,0,111⟩
/-- Rotation entry 3588 in the panel certificates modulo 181. -/
noncomputable def e181x3588 : Entry := ⟨((-10,-830,2585),(-985,2410,770),(-2530,-935,-310)),3,0,150⟩
/-- Rotation entry 3589 in the panel certificates modulo 181. -/
noncomputable def e181x3589 : Entry :=
  ⟨((-756,-2283,-1260),(2205,-1260,960),(-1392,-756,2205)),0,1,83⟩
/-- Rotation entry 3590 in the panel certificates modulo 181. -/
noncomputable def e181x3590 : Entry :=
  ⟨((-2013,-1584,-900),(-1440,2205,-660),(1116,-12,-2475)),0,1,100⟩
/-- Rotation entry 3591 in the panel certificates modulo 181. -/
noncomputable def e181x3591 : Entry := ⟨((-2160,-228,-1629),(-285,2700,0),(-1620,-171,2172)),0,5,12⟩
/-- Rotation entry 3592 in the panel certificates modulo 181. -/
noncomputable def e181x3592 : Entry :=
  ⟨((-1755,-1416,1512),(2040,-837,1584),(-360,2160,1605)),0,5,50⟩
/-- Rotation entry 3593 in the panel certificates modulo 181. -/
noncomputable def e181x3593 : Entry :=
  ⟨((-2280,612,1341),(1260,2091,1188),(-765,1620,-2040)),0,5,165⟩
/-- Rotation entry 3594 in the panel certificates modulo 181. -/
noncomputable def e181x3594 : Entry :=
  ⟨((-1558,-1319,1790),(194,-2258,-1495),(-2215,730,-1390)),3,1,161⟩
/-- Rotation entry 3595 in the panel certificates modulo 181. -/
noncomputable def e181x3595 : Entry := ⟨((710,170,2615),(-2585,490,670),(430,2665,-290)),1,0,113⟩
/-- Rotation entry 3596 in the panel certificates modulo 181. -/
noncomputable def e181x3596 : Entry :=
  ⟨((290,2105,1690),(-1255,1610,-1790),(-2390,-590,1145)),2,0,76⟩
/-- Rotation entry 3597 in the panel certificates modulo 181. -/
noncomputable def e181x3597 : Entry := ⟨((10,730,2615),(1570,-2135,590),(2215,1510,-430)),2,0,98⟩
/-- Rotation entry 3598 in the panel certificates modulo 181. -/
noncomputable def e181x3598 : Entry := ⟨((1790,830,-1865),(2030,-985,1510),(215,2390,1270)),2,0,106⟩
/-- Rotation entry 3599 in the panel certificates modulo 181. -/
noncomputable def e181x3599 : Entry :=
  ⟨((-795,2160,-1440),(-2448,-1125,-336),(-864,1200,2277)),0,3,22⟩
/-- Rotation entry 3600 in the panel certificates modulo 181. -/
noncomputable def e181x3600 : Entry := ⟨((-444,675,2592),(-2133,1500,-756),(1620,2160,-285)),0,3,33⟩
/-- Rotation entry 3601 in the panel certificates modulo 181. -/
noncomputable def e181x3601 : Entry := ⟨((1116,555,2412),(2280,-1260,-765),(963,2340,-984)),0,3,59⟩
/-- Rotation entry 3602 in the panel certificates modulo 181. -/
noncomputable def e181x3602 : Entry := ⟨((-2196,1365,828),(1053,180,2496),(1200,2340,-675)),0,3,126⟩
/-- Rotation entry 3603 in the panel certificates modulo 181. -/
noncomputable def e181x3603 : Entry := ⟨((675,2340,-1200),(96,-1260,-2403),(2628,-555,396)),0,3,128⟩
/-- Rotation entry 3604 in the panel certificates modulo 181. -/
noncomputable def e181x3604 : Entry := ⟨((1440,-315,2280),(2160,-744,-1467),(795,2592,-144)),0,5,77⟩
/-- Rotation entry 3605 in the panel certificates modulo 181. -/
noncomputable def e181x3605 : Entry := ⟨((2615,-10,730),(590,-1570,-2135),(430,2215,-1510)),2,0,70⟩
/-- Rotation entry 3606 in the panel certificates modulo 181. -/
noncomputable def e181x3606 : Entry :=
  ⟨((1270,-215,2390),(1510,-2030,-985),(1865,1790,-830)),2,0,119⟩
/-- Rotation entry 3607 in the panel certificates modulo 181. -/
noncomputable def e181x3607 : Entry :=
  ⟨((-110,2110,-1705),(2695,-110,-310),(310,1705,2090)),2,0,166⟩
/-- Rotation entry 3608 in the panel certificates modulo 181. -/
noncomputable def e181x3608 : Entry :=
  ⟨((1932,180,1899),(-1440,-1635,1620),(-1251,2160,1068)),0,3,26⟩
/-- Rotation entry 3609 in the panel certificates modulo 181. -/
noncomputable def e181x3609 : Entry :=
  ⟨((-360,2160,1605),(-2256,-1125,1008),(1467,-1200,1944)),0,3,50⟩
/-- Rotation entry 3610 in the panel certificates modulo 181. -/
noncomputable def e181x3610 : Entry :=
  ⟨((1392,2205,-756),(756,-1260,-2283),(2205,-960,1260)),0,3,72⟩
/-- Rotation entry 3611 in the panel certificates modulo 181. -/
noncomputable def e181x3611 : Entry := ⟨((660,-765,2520),(2628,360,-579),(-171,2580,828)),0,3,73⟩
/-- Rotation entry 3612 in the panel certificates modulo 181. -/
noncomputable def e181x3612 : Entry :=
  ⟨((-1548,1365,1764),(-2205,-1260,-960),(336,-1980,1827)),0,3,76⟩
/-- Rotation entry 3613 in the panel certificates modulo 181. -/
noncomputable def e181x3613 : Entry := ⟨((-216,315,2688),(-2520,960,-315),(987,2520,-216)),0,3,90⟩
/-- Rotation entry 3614 in the panel certificates modulo 181. -/
noncomputable def e181x3614 : Entry := ⟨((-963,2280,-1116),(-984,765,2412),(2340,1260,555)),0,3,141⟩
/-- Rotation entry 3615 in the panel certificates modulo 181. -/
noncomputable def e181x3615 : Entry :=
  ⟨((2040,765,-1620),(1341,-2280,612),(1188,1260,2091)),0,3,172⟩
/-- Rotation entry 3616 in the panel certificates modulo 181. -/
noncomputable def e181x3616 : Entry :=
  ⟨((1605,1944,-1008),(360,-1467,-2256),(2160,-1200,1125)),0,5,114⟩
/-- Rotation entry 3617 in the panel certificates modulo 181. -/
noncomputable def e181x3617 : Entry :=
  ⟨((1490,1015,2030),(2030,490,-1735),(-1015,2470,-490)),3,0,50⟩
/-- Rotation entry 3618 in the panel certificates modulo 181. -/
noncomputable def e181x3618 : Entry :=
  ⟨((-2615,-10,730),(-590,-1570,-2135),(-430,2215,-1510)),3,0,63⟩
/-- Rotation entry 3619 in the panel certificates modulo 181. -/
noncomputable def e181x3619 : Entry := ⟨((1610,1255,1790),(590,-2390,1145),(-2105,290,1690)),3,0,66⟩
/-- Rotation entry 3620 in the panel certificates modulo 181. -/
noncomputable def e181x3620 : Entry :=
  ⟨((-1270,-215,2390),(-1510,-2030,-985),(-1865,1790,-830)),3,0,122⟩
/-- Rotation entry 3621 in the panel certificates modulo 181. -/
noncomputable def e181x3621 : Entry :=
  ⟨((110,2110,-1705),(-2695,-110,-310),(-310,1705,2090)),3,0,159⟩
/-- Rotation entry 3622 in the panel certificates modulo 181. -/
noncomputable def e181x3622 : Entry :=
  ⟨((-1932,180,1899),(1440,-1635,1620),(1251,2160,1068)),0,2,23⟩
/-- Rotation entry 3623 in the panel certificates modulo 181. -/
noncomputable def e181x3623 : Entry := ⟨((444,675,2592),(2133,1500,-756),(-1620,2160,-285)),0,2,40⟩
/-- Rotation entry 3624 in the panel certificates modulo 181. -/
noncomputable def e181x3624 : Entry :=
  ⟨((360,2160,1605),(2256,-1125,1008),(-1467,-1200,1944)),0,2,47⟩
/-- Rotation entry 3625 in the panel certificates modulo 181. -/
noncomputable def e181x3625 : Entry :=
  ⟨((1548,1365,1764),(2205,-1260,-960),(-336,-1980,1827)),0,2,73⟩
/-- Rotation entry 3626 in the panel certificates modulo 181. -/
noncomputable def e181x3626 : Entry := ⟨((-660,-765,2520),(-2628,360,-579),(171,2580,828)),0,2,76⟩
/-- Rotation entry 3627 in the panel certificates modulo 181. -/
noncomputable def e181x3627 : Entry :=
  ⟨((-1392,2205,-756),(-756,-1260,-2283),(-2205,-960,1260)),0,2,77⟩
/-- Rotation entry 3628 in the panel certificates modulo 181. -/
noncomputable def e181x3628 : Entry := ⟨((216,315,2688),(2520,960,-315),(-987,2520,-216)),0,2,91⟩
/-- Rotation entry 3629 in the panel certificates modulo 181. -/
noncomputable def e181x3629 : Entry :=
  ⟨((2196,1365,828),(-1053,180,2496),(-1200,2340,-675)),0,2,123⟩
/-- Rotation entry 3630 in the panel certificates modulo 181. -/
noncomputable def e181x3630 : Entry := ⟨((963,2280,-1116),(984,765,2412),(-2340,1260,555)),0,2,144⟩
/-- Rotation entry 3631 in the panel certificates modulo 181. -/
noncomputable def e181x3631 : Entry :=
  ⟨((-2040,765,-1620),(-1341,-2280,612),(-1188,1260,2091)),0,2,177⟩
/-- Rotation entry 3632 in the panel certificates modulo 181. -/
noncomputable def e181x3632 : Entry :=
  ⟨((-1440,-315,2280),(-2160,-744,-1467),(-795,2592,-144)),0,5,72⟩
/-- Rotation entry 3633 in the panel certificates modulo 181. -/
noncomputable def e181x3633 : Entry :=
  ⟨((-1605,1944,-1008),(-360,-1467,-2256),(-2160,-1200,1125)),0,5,107⟩
/-- Rotation entry 3634 in the panel certificates modulo 181. -/
noncomputable def e181x3634 : Entry :=
  ⟨((-290,2105,1690),(1255,1610,-1790),(2390,-590,1145)),3,0,73⟩
/-- Rotation entry 3635 in the panel certificates modulo 181. -/
noncomputable def e181x3635 : Entry := ⟨((-10,730,2615),(-1570,-2135,590),(-2215,1510,-430)),3,0,99⟩
/-- Rotation entry 3636 in the panel certificates modulo 181. -/
noncomputable def e181x3636 : Entry :=
  ⟨((-1790,830,-1865),(-2030,-985,1510),(-215,2390,1270)),3,0,103⟩
/-- Rotation entry 3637 in the panel certificates modulo 181. -/
noncomputable def e181x3637 : Entry := ⟨((795,2160,-1440),(2448,-1125,-336),(864,1200,2277)),0,2,27⟩
/-- Rotation entry 3638 in the panel certificates modulo 181. -/
noncomputable def e181x3638 : Entry :=
  ⟨((-1116,555,2412),(-2280,-1260,-765),(-963,2340,-984)),0,2,58⟩
/-- Rotation entry 3639 in the panel certificates modulo 181. -/
noncomputable def e181x3639 : Entry :=
  ⟨((-675,2340,-1200),(-96,-1260,-2403),(-2628,-555,396)),0,2,133⟩
/-- Rotation entry 3640 in the panel certificates modulo 181. -/
noncomputable def e181x3640 : Entry := ⟨((-710,170,2615),(2585,490,670),(-430,2665,-290)),4,0,108⟩
/-- Rotation entry 3641 in the panel certificates modulo 181. -/
noncomputable def e181x3641 : Entry :=
  ⟨((-830,2222,-1321),(1865,-446,-1922),(-1790,-1495,-1390)),4,6,15⟩
/-- Rotation entry 3642 in the panel certificates modulo 181. -/
noncomputable def e181x3642 : Entry := ⟨((710,2615,170),(-2585,670,490),(430,-290,2665)),1,0,131⟩
/-- Rotation entry 3643 in the panel certificates modulo 181. -/
noncomputable def e181x3643 : Entry :=
  ⟨((1620,2091,-612),(765,-1260,-2280),(-2040,1188,-1341)),0,5,65⟩
/-- Rotation entry 3644 in the panel certificates modulo 181. -/
noncomputable def e181x3644 : Entry :=
  ⟨((1365,1548,1764),(-1980,-336,1827),(-1260,2205,-960)),0,5,92⟩
/-- Rotation entry 3645 in the panel certificates modulo 181. -/
noncomputable def e181x3645 : Entry :=
  ⟨((830,-1321,2222),(-1865,-1922,-446),(1790,-1390,-1495)),1,5,20⟩
/-- Rotation entry 3646 in the panel certificates modulo 181. -/
noncomputable def e181x3646 : Entry := ⟨((-180,360,2685),(2160,-1605,360),(-1635,-2160,180)),0,0,43⟩
/-- Rotation entry 3647 in the panel certificates modulo 181. -/
noncomputable def e181x3647 : Entry :=
  ⟨((1810,-1090,1705),(905,-1610,-1990),(1810,1895,-710)),3,0,54⟩
/-- Rotation entry 3648 in the panel certificates modulo 181. -/
noncomputable def e181x3648 : Entry := ⟨((10,2615,730),(1570,590,-2135),(2215,-430,1510)),3,0,56⟩
/-- Rotation entry 3649 in the panel certificates modulo 181. -/
noncomputable def e181x3649 : Entry :=
  ⟨((290,1690,2105),(-1255,-1790,1610),(-2390,1145,-590)),3,0,79⟩
/-- Rotation entry 3650 in the panel certificates modulo 181. -/
noncomputable def e181x3650 : Entry := ⟨((1790,-1865,830),(2030,1510,-985),(215,1270,2390)),3,0,121⟩
/-- Rotation entry 3651 in the panel certificates modulo 181. -/
noncomputable def e181x3651 : Entry :=
  ⟨((-795,-1440,2160),(-2448,-336,-1125),(-864,2277,1200)),0,4,25⟩
/-- Rotation entry 3652 in the panel certificates modulo 181. -/
noncomputable def e181x3652 : Entry := ⟨((-444,2592,675),(-2133,-756,1500),(1620,-285,2160)),0,4,31⟩
/-- Rotation entry 3653 in the panel certificates modulo 181. -/
noncomputable def e181x3653 : Entry := ⟨((1116,2412,555),(2280,-765,-1260),(963,-984,2340)),0,4,101⟩
/-- Rotation entry 3654 in the panel certificates modulo 181. -/
noncomputable def e181x3654 : Entry := ⟨((675,-1200,2340),(96,-2403,-1260),(2628,396,-555)),0,4,110⟩
/-- Rotation entry 3655 in the panel certificates modulo 181. -/
noncomputable def e181x3655 : Entry := ⟨((-2196,828,1365),(1053,2496,180),(1200,-675,2340)),0,4,115⟩
/-- Rotation entry 3656 in the panel certificates modulo 181. -/
noncomputable def e181x3656 : Entry := ⟨((1440,2280,-315),(-2160,1467,744),(795,-144,2592)),0,6,83⟩
/-- Rotation entry 3657 in the panel certificates modulo 181. -/
noncomputable def e181x3657 : Entry := ⟨((2615,730,-10),(590,-2135,-1570),(430,-1510,2215)),3,0,89⟩
/-- Rotation entry 3658 in the panel certificates modulo 181. -/
noncomputable def e181x3658 : Entry :=
  ⟨((-1610,1790,1255),(-590,1145,-2390),(-2105,-1690,-290)),3,0,93⟩
/-- Rotation entry 3659 in the panel certificates modulo 181. -/
noncomputable def e181x3659 : Entry :=
  ⟨((1270,2390,-215),(1510,-985,-2030),(1865,-830,1790)),3,0,104⟩
/-- Rotation entry 3660 in the panel certificates modulo 181. -/
noncomputable def e181x3660 : Entry := ⟨((2410,-250,1225),(1250,535,-2350),(-25,2650,590)),3,0,168⟩
/-- Rotation entry 3661 in the panel certificates modulo 181. -/
noncomputable def e181x3661 : Entry :=
  ⟨((-110,-1705,2110),(2695,-310,-110),(310,2090,1705)),3,0,169⟩
/-- Rotation entry 3662 in the panel certificates modulo 181. -/
noncomputable def e181x3662 : Entry :=
  ⟨((1932,1899,180),(-1440,1620,-1635),(-1251,1068,2160)),0,4,28⟩
/-- Rotation entry 3663 in the panel certificates modulo 181. -/
noncomputable def e181x3663 : Entry :=
  ⟨((-360,1605,2160),(-2256,1008,-1125),(1467,1944,-1200)),0,4,52⟩
/-- Rotation entry 3664 in the panel certificates modulo 181. -/
noncomputable def e181x3664 : Entry := ⟨((-216,2688,315),(-2520,-315,960),(987,-216,2520)),0,4,64⟩
/-- Rotation entry 3665 in the panel certificates modulo 181. -/
noncomputable def e181x3665 : Entry :=
  ⟨((-1548,1764,1365),(-2205,-960,-1260),(336,1827,-1980)),0,4,79⟩
/-- Rotation entry 3666 in the panel certificates modulo 181. -/
noncomputable def e181x3666 : Entry :=
  ⟨((1392,-756,2205),(756,-2283,-1260),(2205,1260,-960)),0,4,82⟩
/-- Rotation entry 3667 in the panel certificates modulo 181. -/
noncomputable def e181x3667 : Entry := ⟨((660,2520,-765),(2628,-579,360),(-171,828,2580)),0,4,86⟩
/-- Rotation entry 3668 in the panel certificates modulo 181. -/
noncomputable def e181x3668 : Entry := ⟨((-963,-1116,2280),(-984,2412,765),(2340,555,1260)),0,4,154⟩
/-- Rotation entry 3669 in the panel certificates modulo 181. -/
noncomputable def e181x3669 : Entry :=
  ⟨((2040,-1620,765),(1341,612,-2280),(1188,2091,1260)),0,4,178⟩
/-- Rotation entry 3670 in the panel certificates modulo 181. -/
noncomputable def e181x3670 : Entry :=
  ⟨((1605,-1008,1944),(360,-2256,-1467),(2160,1125,-1200)),0,6,129⟩
/-- Rotation entry 3671 in the panel certificates modulo 181. -/
noncomputable def e181x3671 : Entry :=
  ⟨((1490,2030,1015),(2030,-1735,490),(-1015,-490,2470)),2,0,52⟩
/-- Rotation entry 3672 in the panel certificates modulo 181. -/
noncomputable def e181x3672 : Entry :=
  ⟨((-1810,-1090,1705),(-905,-1610,-1990),(-1810,1895,-710)),2,0,54⟩
/-- Rotation entry 3673 in the panel certificates modulo 181. -/
noncomputable def e181x3673 : Entry := ⟨((1610,1790,1255),(590,1145,-2390),(-2105,1690,290)),2,0,88⟩
/-- Rotation entry 3674 in the panel certificates modulo 181. -/
noncomputable def e181x3674 : Entry :=
  ⟨((-2615,730,-10),(-590,-2135,-1570),(-430,-1510,2215)),2,0,92⟩
/-- Rotation entry 3675 in the panel certificates modulo 181. -/
noncomputable def e181x3675 : Entry :=
  ⟨((-1270,2390,-215),(-1510,-985,-2030),(-1865,-830,1790)),2,0,105⟩
/-- Rotation entry 3676 in the panel certificates modulo 181. -/
noncomputable def e181x3676 : Entry :=
  ⟨((110,-1705,2110),(-2695,-310,-110),(-310,2090,1705)),2,0,168⟩
/-- Rotation entry 3677 in the panel certificates modulo 181. -/
noncomputable def e181x3677 : Entry := ⟨((-2410,-250,1225),(-1250,535,-2350),(25,2650,590)),2,0,169⟩
/-- Rotation entry 3678 in the panel certificates modulo 181. -/
noncomputable def e181x3678 : Entry :=
  ⟨((-1932,1899,180),(1440,1620,-1635),(1251,1068,2160)),0,1,21⟩
/-- Rotation entry 3679 in the panel certificates modulo 181. -/
noncomputable def e181x3679 : Entry := ⟨((444,2592,675),(2133,-756,1500),(-1620,-285,2160)),0,1,42⟩
/-- Rotation entry 3680 in the panel certificates modulo 181. -/
noncomputable def e181x3680 : Entry :=
  ⟨((360,1605,2160),(2256,1008,-1125),(-1467,1944,-1200)),0,1,45⟩
/-- Rotation entry 3681 in the panel certificates modulo 181. -/
noncomputable def e181x3681 : Entry := ⟨((216,2688,315),(2520,-315,960),(-987,-216,2520)),0,1,69⟩
/-- Rotation entry 3682 in the panel certificates modulo 181. -/
noncomputable def e181x3682 : Entry := ⟨((-660,2520,-765),(-2628,-579,360),(171,828,2580)),0,1,79⟩
/-- Rotation entry 3683 in the panel certificates modulo 181. -/
noncomputable def e181x3683 : Entry :=
  ⟨((-1392,-756,2205),(-756,-2283,-1260),(-2205,1260,-960)),0,1,83⟩
/-- Rotation entry 3684 in the panel certificates modulo 181. -/
noncomputable def e181x3684 : Entry :=
  ⟨((1548,1764,1365),(2205,-960,-1260),(-336,1827,-1980)),0,1,86⟩
/-- Rotation entry 3685 in the panel certificates modulo 181. -/
noncomputable def e181x3685 : Entry :=
  ⟨((2196,828,1365),(-1053,2496,180),(-1200,-675,2340)),0,1,118⟩
/-- Rotation entry 3686 in the panel certificates modulo 181. -/
noncomputable def e181x3686 : Entry := ⟨((963,-1116,2280),(984,2412,765),(-2340,555,1260)),0,1,147⟩
/-- Rotation entry 3687 in the panel certificates modulo 181. -/
noncomputable def e181x3687 : Entry :=
  ⟨((-2040,-1620,765),(-1341,612,-2280),(-1188,2091,1260)),0,1,171⟩
/-- Rotation entry 3688 in the panel certificates modulo 181. -/
noncomputable def e181x3688 : Entry := ⟨((-1440,2280,-315),(2160,1467,744),(-795,-144,2592)),0,6,82⟩
/-- Rotation entry 3689 in the panel certificates modulo 181. -/
noncomputable def e181x3689 : Entry :=
  ⟨((-1605,-1008,1944),(-360,-2256,-1467),(-2160,1125,-1200)),0,6,132⟩
/-- Rotation entry 3690 in the panel certificates modulo 181. -/
noncomputable def e181x3690 : Entry := ⟨((-10,2615,730),(-1570,590,-2135),(-2215,-430,1510)),2,0,61⟩
/-- Rotation entry 3691 in the panel certificates modulo 181. -/
noncomputable def e181x3691 : Entry :=
  ⟨((-290,1690,2105),(1255,-1790,1610),(2390,1145,-590)),2,0,86⟩
/-- Rotation entry 3692 in the panel certificates modulo 181. -/
noncomputable def e181x3692 : Entry :=
  ⟨((-1790,-1865,830),(-2030,1510,-985),(-215,1270,2390)),2,0,120⟩
/-- Rotation entry 3693 in the panel certificates modulo 181. -/
noncomputable def e181x3693 : Entry := ⟨((795,-1440,2160),(2448,-336,-1125),(864,2277,1200)),0,1,24⟩
/-- Rotation entry 3694 in the panel certificates modulo 181. -/
noncomputable def e181x3694 : Entry :=
  ⟨((-1116,2412,555),(-2280,-765,-1260),(-963,-984,2340)),0,1,96⟩
/-- Rotation entry 3695 in the panel certificates modulo 181. -/
noncomputable def e181x3695 : Entry :=
  ⟨((-675,-1200,2340),(-96,-2403,-1260),(-2628,396,-555)),0,1,111⟩
/-- Rotation entry 3696 in the panel certificates modulo 181. -/
noncomputable def e181x3696 : Entry := ⟨((-710,2615,170),(2585,670,490),(-430,-290,2665)),4,0,130⟩
/-- Rotation entry 3697 in the panel certificates modulo 181. -/
noncomputable def e181x3697 : Entry :=
  ⟨((-1620,2091,-612),(-765,-1260,-2280),(2040,1188,-1341)),0,5,68⟩
/-- Rotation entry 3698 in the panel certificates modulo 181. -/
noncomputable def e181x3698 : Entry :=
  ⟨((-1365,1548,1764),(1980,-336,1827),(1260,2205,-960)),0,5,89⟩
/-- Rotation entry 3699 in the panel certificates modulo 181. -/
noncomputable def e181x3699 : Entry := ⟨((2715,0,0),(0,0,-2715),(0,-2715,0)),0,0,0⟩
/-- Rotation entry 3700 in the panel certificates modulo 181. -/
noncomputable def e181x3700 : Entry := ⟨((1810,1810,-905),(905,-1810,-1810),(1810,-905,1810)),1,0,0⟩
/-- Rotation entry 3701 in the panel certificates modulo 181. -/
noncomputable def e181x3701 : Entry := ⟨((905,-1810,1810),(-1810,905,1810),(1810,1810,905)),2,0,0⟩
/-- Rotation entry 3702 in the panel certificates modulo 181. -/
noncomputable def e181x3702 : Entry :=
  ⟨((1810,-1810,-905),(905,1810,-1810),(-1810,-905,-1810)),3,0,0⟩
/-- Rotation entry 3703 in the panel certificates modulo 181. -/
noncomputable def e181x3703 : Entry := ⟨((2172,-1629,0),(0,0,2715),(-1629,-2172,0)),0,1,0⟩
/-- Rotation entry 3704 in the panel certificates modulo 181. -/
noncomputable def e181x3704 : Entry := ⟨((1629,0,2172),(0,2715,0),(2172,0,-1629)),0,2,0⟩
/-- Rotation entry 3705 in the panel certificates modulo 181. -/
noncomputable def e181x3705 : Entry := ⟨((2172,0,1629),(-1629,0,2172),(0,-2715,0)),0,3,0⟩
/-- Rotation entry 3706 in the panel certificates modulo 181. -/
noncomputable def e181x3706 : Entry := ⟨((1629,-2172,0),(-2172,-1629,0),(0,0,2715)),0,4,0⟩
/-- Rotation entry 3707 in the panel certificates modulo 181. -/
noncomputable def e181x3707 : Entry := ⟨((0,-1629,-2172),(0,2172,-1629),(2715,0,0)),0,5,0⟩
/-- Rotation entry 3708 in the panel certificates modulo 181. -/
noncomputable def e181x3708 : Entry := ⟨((1810,-1810,905),(-905,362,2534),(1810,1991,362)),4,6,0⟩
/-- Rotation entry 3709 in the panel certificates modulo 181. -/
noncomputable def e181x3709 : Entry := ⟨((1810,362,-1991),(905,-2534,362),(-1810,-905,-1810)),3,6,0⟩
/-- Rotation entry 3710 in the panel certificates modulo 181. -/
noncomputable def e181x3710 : Entry := ⟨((0,-2715,0),(-2715,0,0),(0,0,-2715)),0,0,0⟩
/-- Rotation entry 3711 in the panel certificates modulo 181. -/
noncomputable def e181x3711 : Entry := ⟨((1810,1810,-905),(-905,1810,1810),(1810,-905,1810)),1,0,0⟩
/-- Rotation entry 3712 in the panel certificates modulo 181. -/
noncomputable def e181x3712 : Entry := ⟨((905,2534,-362),(-1810,905,1810),(1810,-362,1991)),2,6,0⟩
/-- Rotation entry 3713 in the panel certificates modulo 181. -/
noncomputable def e181x3713 : Entry := ⟨((0,1629,-2172),(-2715,0,0),(0,-2172,-1629)),0,6,0⟩
/-- Rotation entry 3714 in the panel certificates modulo 181. -/
noncomputable def e181x3714 : Entry := ⟨((360,180,-2685),(-1605,-2160,-360),(2160,-1635,180)),0,0,1⟩
/-- Rotation entry 3715 in the panel certificates modulo 181. -/
noncomputable def e181x3715 : Entry := ⟨((1605,2160,-360),(360,180,2685),(2160,-1635,-180)),0,0,2⟩
/-- Rotation entry 3716 in the panel certificates modulo 181. -/
noncomputable def e181x3716 : Entry :=
  ⟨((2160,180,-1635),(-360,2685,-180),(-1605,-360,-2160)),0,0,3⟩
/-- Rotation entry 3717 in the panel certificates modulo 181. -/
noncomputable def e181x3717 : Entry := ⟨((2160,180,1635),(-360,2685,180),(1605,360,-2160)),0,0,4⟩
/-- Rotation entry 3718 in the panel certificates modulo 181. -/
noncomputable def e181x3718 : Entry :=
  ⟨((1605,-360,2160),(-360,-2685,-180),(2160,-180,-1635)),0,0,5⟩
/-- Rotation entry 3719 in the panel certificates modulo 181. -/
noncomputable def e181x3719 : Entry :=
  ⟨((1605,-360,-2160),(-360,-2685,180),(-2160,180,-1635)),0,0,6⟩
/-- Rotation entry 3720 in the panel certificates modulo 181. -/
noncomputable def e181x3720 : Entry :=
  ⟨((360,-180,-2685),(-1605,2160,-360),(-2160,-1635,-180)),0,0,7⟩
/-- Rotation entry 3721 in the panel certificates modulo 181. -/
noncomputable def e181x3721 : Entry := ⟨((2160,1635,-180),(360,-180,2685),(1605,-2160,-360)),0,0,8⟩
/-- Rotation entry 3722 in the panel certificates modulo 181. -/
noncomputable def e181x3722 : Entry := ⟨((0,0,-2715),(285,2700,0),(2700,-285,0)),0,0,9⟩
/-- Rotation entry 3723 in the panel certificates modulo 181. -/
noncomputable def e181x3723 : Entry := ⟨((2700,0,-285),(285,0,2700),(0,-2715,0)),0,0,10⟩
/-- Rotation entry 3724 in the panel certificates modulo 181. -/
noncomputable def e181x3724 : Entry := ⟨((2700,285,0),(0,0,2715),(-285,2700,0)),0,0,12⟩
/-- Rotation entry 3725 in the panel certificates modulo 181. -/
noncomputable def e181x3725 : Entry :=
  ⟨((285,-2160,-1620),(2160,-795,1440),(1620,1440,-1635)),0,0,13⟩
/-- Rotation entry 3726 in the panel certificates modulo 181. -/
noncomputable def e181x3726 : Entry :=
  ⟨((2160,-795,-1440),(-1620,-1440,-1635),(285,-2160,1620)),0,0,14⟩
/-- Rotation entry 3727 in the panel certificates modulo 181. -/
noncomputable def e181x3727 : Entry :=
  ⟨((285,-1620,-2160),(1620,-1635,1440),(2160,1440,-795)),0,0,15⟩
/-- Rotation entry 3728 in the panel certificates modulo 181. -/
noncomputable def e181x3728 : Entry :=
  ⟨((1620,-1635,-1440),(-285,1620,-2160),(-2160,-1440,-795)),0,0,16⟩
/-- Rotation entry 3729 in the panel certificates modulo 181. -/
noncomputable def e181x3729 : Entry := ⟨((2160,-1440,795),(285,1620,2160),(1620,1635,-1440)),0,0,18⟩
/-- Rotation entry 3730 in the panel certificates modulo 181. -/
noncomputable def e181x3730 : Entry :=
  ⟨((2160,795,-1440),(-285,-2160,-1620),(1620,-1440,1635)),0,0,20⟩
/-- Rotation entry 3731 in the panel certificates modulo 181. -/
noncomputable def e181x3731 : Entry :=
  ⟨((2160,-285,1620),(795,-2160,-1440),(1440,1620,-1635)),0,0,21⟩
/-- Rotation entry 3732 in the panel certificates modulo 181. -/
noncomputable def e181x3732 : Entry :=
  ⟨((2160,1620,-285),(-1440,1635,-1620),(795,-1440,-2160)),0,0,23⟩
/-- Rotation entry 3733 in the panel certificates modulo 181. -/
noncomputable def e181x3733 : Entry :=
  ⟨((2160,-1620,-285),(-795,-1440,2160),(1440,1635,1620)),0,0,25⟩
/-- Rotation entry 3734 in the panel certificates modulo 181. -/
noncomputable def e181x3734 : Entry :=
  ⟨((-795,-1440,-2160),(1440,1635,-1620),(2160,-1620,285)),0,0,26⟩
/-- Rotation entry 3735 in the panel certificates modulo 181. -/
noncomputable def e181x3735 : Entry :=
  ⟨((1440,-1620,-1635),(-2160,-285,-1620),(795,2160,-1440)),0,0,27⟩
/-- Rotation entry 3736 in the panel certificates modulo 181. -/
noncomputable def e181x3736 : Entry := ⟨((1440,-1620,1635),(795,2160,1440),(2160,285,-1620)),0,0,28⟩
/-- Rotation entry 3737 in the panel certificates modulo 181. -/
noncomputable def e181x3737 : Entry := ⟨((180,360,-2685),(2160,1605,360),(1635,-2160,-180)),0,0,29⟩
/-- Rotation entry 3738 in the panel certificates modulo 181. -/
noncomputable def e181x3738 : Entry := ⟨((1635,-2160,180),(180,360,2685),(-2160,-1605,360)),0,0,30⟩
/-- Rotation entry 3739 in the panel certificates modulo 181. -/
noncomputable def e181x3739 : Entry :=
  ⟨((1635,-1620,-1440),(-1620,285,-2160),(-1440,-2160,795)),0,0,31⟩
/-- Rotation entry 3740 in the panel certificates modulo 181. -/
noncomputable def e181x3740 : Entry :=
  ⟨((1635,-1440,-1620),(1440,-795,2160),(-1620,-2160,285)),0,0,33⟩
/-- Rotation entry 3741 in the panel certificates modulo 181. -/
noncomputable def e181x3741 : Entry :=
  ⟨((1620,2160,285),(1635,-1440,1620),(1440,-795,-2160)),0,0,34⟩
/-- Rotation entry 3742 in the panel certificates modulo 181. -/
noncomputable def e181x3742 : Entry := ⟨((1635,-180,-2160),(180,-2685,360),(2160,360,1605)),0,0,35⟩
/-- Rotation entry 3743 in the panel certificates modulo 181. -/
noncomputable def e181x3743 : Entry := ⟨((1635,180,2160),(-2160,360,1605),(-180,-2685,360)),0,0,38⟩
/-- Rotation entry 3744 in the panel certificates modulo 181. -/
noncomputable def e181x3744 : Entry :=
  ⟨((1620,-2160,-285),(-1635,-1440,1620),(-1440,-795,-2160)),0,0,39⟩
/-- Rotation entry 3745 in the panel certificates modulo 181. -/
noncomputable def e181x3745 : Entry := ⟨((1635,1440,1620),(1440,795,-2160),(1620,-2160,285)),0,0,40⟩
/-- Rotation entry 3746 in the panel certificates modulo 181. -/
noncomputable def e181x3746 : Entry :=
  ⟨((1440,-2160,-795),(-1635,-1620,1440),(1620,285,2160)),0,0,41⟩
/-- Rotation entry 3747 in the panel certificates modulo 181. -/
noncomputable def e181x3747 : Entry := ⟨((2160,-1605,360),(-1635,-2160,180),(-180,360,2685)),0,0,43⟩
/-- Rotation entry 3748 in the panel certificates modulo 181. -/
noncomputable def e181x3748 : Entry := ⟨((-180,360,-2685),(1635,2160,180),(2160,-1605,-360)),0,0,44⟩
/-- Rotation entry 3749 in the panel certificates modulo 181. -/
noncomputable def e181x3749 : Entry :=
  ⟨((180,2160,-1635),(-360,-1605,-2160),(2685,-360,-180)),0,0,45⟩
/-- Rotation entry 3750 in the panel certificates modulo 181. -/
noncomputable def e181x3750 : Entry := ⟨((2685,-180,-360),(360,2160,1605),(-180,1635,-2160)),0,0,47⟩
/-- Rotation entry 3751 in the panel certificates modulo 181. -/
noncomputable def e181x3751 : Entry := ⟨((2685,180,-360),(360,-2160,1605),(180,1635,2160)),0,0,49⟩
/-- Rotation entry 3752 in the panel certificates modulo 181. -/
noncomputable def e181x3752 : Entry := ⟨((2685,180,360),(-180,-1635,2160),(-360,2160,1605)),0,0,50⟩
/-- Rotation entry 3753 in the panel certificates modulo 181. -/
noncomputable def e181x3753 : Entry := ⟨((2685,360,180),(-360,1605,2160),(-180,2160,-1635)),0,0,52⟩
/-- Rotation entry 3754 in the panel certificates modulo 181. -/
noncomputable def e181x3754 : Entry := ⟨((0,-285,-2700),(-2715,0,0),(0,-2700,285)),0,0,53⟩
/-- Rotation entry 3755 in the panel certificates modulo 181. -/
noncomputable def e181x3755 : Entry := ⟨((0,285,-2700),(0,2700,285),(2715,0,0)),0,0,54⟩
/-- Rotation entry 3756 in the panel certificates modulo 181. -/
noncomputable def e181x3756 : Entry :=
  ⟨((2520,-765,-660),(315,2280,-1440),(-960,-1260,-2205)),0,0,56⟩
/-- Rotation entry 3757 in the panel certificates modulo 181. -/
noncomputable def e181x3757 : Entry := ⟨((2280,1260,765),(-1440,2205,660),(-315,-960,2520)),0,0,58⟩
/-- Rotation entry 3758 in the panel certificates modulo 181. -/
noncomputable def e181x3758 : Entry := ⟨((2520,-660,765),(-315,1440,2280),(960,2205,-1260)),0,0,60⟩
/-- Rotation entry 3759 in the panel certificates modulo 181. -/
noncomputable def e181x3759 : Entry := ⟨((2280,315,1440),(765,-2520,-660),(1260,960,-2205)),0,0,63⟩
/-- Rotation entry 3760 in the panel certificates modulo 181. -/
noncomputable def e181x3760 : Entry :=
  ⟨((765,-2280,1260),(-660,-1440,-2205),(2520,315,-960)),0,0,64⟩
/-- Rotation entry 3761 in the panel certificates modulo 181. -/
noncomputable def e181x3761 : Entry := ⟨((1260,2205,960),(-2280,1440,-315),(765,660,-2520)),0,0,67⟩
/-- Rotation entry 3762 in the panel certificates modulo 181. -/
noncomputable def e181x3762 : Entry :=
  ⟨((-765,-1260,-2280),(660,2205,-1440),(2520,-960,-315)),0,0,68⟩
/-- Rotation entry 3763 in the panel certificates modulo 181. -/
noncomputable def e181x3763 : Entry := ⟨((2520,-315,960),(-660,1440,2205),(-765,-2280,1260)),0,0,69⟩
/-- Rotation entry 3764 in the panel certificates modulo 181. -/
noncomputable def e181x3764 : Entry := ⟨((2280,-315,-1440),(-1260,960,-2205),(765,2520,660)),0,0,70⟩
/-- Rotation entry 3765 in the panel certificates modulo 181. -/
noncomputable def e181x3765 : Entry := ⟨((2205,-1440,-660),(960,315,2520),(1260,2280,-765)),0,0,71⟩
/-- Rotation entry 3766 in the panel certificates modulo 181. -/
noncomputable def e181x3766 : Entry :=
  ⟨((2205,-1260,-960),(660,-765,2520),(-1440,-2280,-315)),0,0,73⟩
/-- Rotation entry 3767 in the panel certificates modulo 181. -/
noncomputable def e181x3767 : Entry := ⟨((960,2520,-315),(-1260,765,2280),(2205,-660,1440)),0,0,74⟩
/-- Rotation entry 3768 in the panel certificates modulo 181. -/
noncomputable def e181x3768 : Entry := ⟨((2205,660,-1440),(1260,765,2280),(-960,2520,-315)),0,0,75⟩
/-- Rotation entry 3769 in the panel certificates modulo 181. -/
noncomputable def e181x3769 : Entry := ⟨((660,765,-2520),(1440,-2280,-315),(2205,1260,960)),0,0,76⟩
/-- Rotation entry 3770 in the panel certificates modulo 181. -/
noncomputable def e181x3770 : Entry := ⟨((2205,960,-1260),(1440,-315,2280),(-660,2520,765)),0,0,77⟩
/-- Rotation entry 3771 in the panel certificates modulo 181. -/
noncomputable def e181x3771 : Entry := ⟨((1260,-2280,765),(-960,315,2520),(2205,1440,660)),0,0,78⟩
/-- Rotation entry 3772 in the panel certificates modulo 181. -/
noncomputable def e181x3772 : Entry := ⟨((1440,-315,-2280),(660,-2520,765),(2205,960,1260)),0,0,79⟩
/-- Rotation entry 3773 in the panel certificates modulo 181. -/
noncomputable def e181x3773 : Entry :=
  ⟨((1260,-2280,-765),(-2205,-1440,660),(960,-315,2520)),0,0,80⟩
/-- Rotation entry 3774 in the panel certificates modulo 181. -/
noncomputable def e181x3774 : Entry := ⟨((2205,660,1440),(-1260,-765,2280),(960,-2520,-315)),0,0,81⟩
/-- Rotation entry 3775 in the panel certificates modulo 181. -/
noncomputable def e181x3775 : Entry := ⟨((2205,1260,-960),(-1440,2280,-315),(660,765,2520)),0,0,82⟩
/-- Rotation entry 3776 in the panel certificates modulo 181. -/
noncomputable def e181x3776 : Entry := ⟨((2205,-1260,960),(-1440,-2280,315),(-660,765,2520)),0,0,83⟩
/-- Rotation entry 3777 in the panel certificates modulo 181. -/
noncomputable def e181x3777 : Entry :=
  ⟨((-960,-2520,-315),(1260,-765,2280),(2205,-660,-1440)),0,0,84⟩
/-- Rotation entry 3778 in the panel certificates modulo 181. -/
noncomputable def e181x3778 : Entry := ⟨((960,315,-2520),(-2205,1440,-660),(1260,2280,765)),0,0,85⟩
/-- Rotation entry 3779 in the panel certificates modulo 181. -/
noncomputable def e181x3779 : Entry := ⟨((765,2520,-660),(-1260,960,2205),(2280,-315,1440)),0,0,88⟩
/-- Rotation entry 3780 in the panel certificates modulo 181. -/
noncomputable def e181x3780 : Entry :=
  ⟨((2280,-1440,-315),(-1260,-2205,960),(-765,-660,-2520)),0,0,89⟩
/-- Rotation entry 3781 in the panel certificates modulo 181. -/
noncomputable def e181x3781 : Entry := ⟨((2520,-960,315),(-765,-1260,2280),(660,2205,1440)),0,0,90⟩
/-- Rotation entry 3782 in the panel certificates modulo 181. -/
noncomputable def e181x3782 : Entry := ⟨((2520,960,-315),(-765,1260,-2280),(-660,2205,1440)),0,0,91⟩
/-- Rotation entry 3783 in the panel certificates modulo 181. -/
noncomputable def e181x3783 : Entry :=
  ⟨((765,-660,-2520),(-2280,-1440,-315),(-1260,2205,-960)),0,0,92⟩
/-- Rotation entry 3784 in the panel certificates modulo 181. -/
noncomputable def e181x3784 : Entry :=
  ⟨((2280,315,-1440),(-765,2520,-660),(-1260,-960,-2205)),0,0,93⟩
/-- Rotation entry 3785 in the panel certificates modulo 181. -/
noncomputable def e181x3785 : Entry :=
  ⟨((660,1440,-2205),(-2520,-315,-960),(765,-2280,-1260)),0,0,94⟩
/-- Rotation entry 3786 in the panel certificates modulo 181. -/
noncomputable def e181x3786 : Entry := ⟨((1440,-660,-2205),(-315,2520,-960),(2280,765,1260)),0,0,96⟩
/-- Rotation entry 3787 in the panel certificates modulo 181. -/
noncomputable def e181x3787 : Entry := ⟨((1440,2205,-660),(315,-960,-2520),(2280,-1260,765)),0,0,97⟩
/-- Rotation entry 3788 in the panel certificates modulo 181. -/
noncomputable def e181x3788 : Entry :=
  ⟨((-960,-2205,-1260),(315,-1440,2280),(2520,-660,-765)),0,0,98⟩
/-- Rotation entry 3789 in the panel certificates modulo 181. -/
noncomputable def e181x3789 : Entry := ⟨((960,-2205,-1260),(315,1440,-2280),(2520,660,765)),0,0,99⟩
/-- Rotation entry 3790 in the panel certificates modulo 181. -/
noncomputable def e181x3790 : Entry := ⟨((1440,-2205,660),(315,960,2520),(-2280,-1260,765)),0,0,100⟩
/-- Rotation entry 3791 in the panel certificates modulo 181. -/
noncomputable def e181x3791 : Entry :=
  ⟨((-315,-2520,960),(-1440,-660,-2205),(2280,-765,-1260)),0,0,101⟩
/-- Rotation entry 3792 in the panel certificates modulo 181. -/
noncomputable def e181x3792 : Entry :=
  ⟨((960,1260,-2205),(-2520,765,-660),(-315,-2280,-1440)),0,0,102⟩
/-- Rotation entry 3793 in the panel certificates modulo 181. -/
noncomputable def e181x3793 : Entry :=
  ⟨((900,-660,-2475),(-660,2475,-900),(-2475,-900,-660)),0,0,103⟩
/-- Rotation entry 3794 in the panel certificates modulo 181. -/
noncomputable def e181x3794 : Entry :=
  ⟨((-660,-900,-2475),(-900,2475,-660),(2475,660,-900)),0,0,104⟩
/-- Rotation entry 3795 in the panel certificates modulo 181. -/
noncomputable def e181x3795 : Entry := ⟨((900,2475,-660),(-2475,660,-900),(660,-900,-2475)),0,0,105⟩
/-- Rotation entry 3796 in the panel certificates modulo 181. -/
noncomputable def e181x3796 : Entry :=
  ⟨((2475,-900,-660),(-900,-660,-2475),(660,2475,-900)),0,0,106⟩
/-- Rotation entry 3797 in the panel certificates modulo 181. -/
noncomputable def e181x3797 : Entry :=
  ⟨((2160,1200,-1125),(1500,-675,2160),(-675,2340,1200)),0,0,107⟩
/-- Rotation entry 3798 in the panel certificates modulo 181. -/
noncomputable def e181x3798 : Entry :=
  ⟨((2340,-675,-1200),(-675,1500,-2160),(1200,2160,1125)),0,0,108⟩
/-- Rotation entry 3799 in the panel certificates modulo 181. -/
noncomputable def e181x3799 : Entry :=
  ⟨((2160,-1125,-1200),(675,-1200,2340),(-1500,-2160,-675)),0,0,110⟩
/-- Rotation entry 3800 in the panel certificates modulo 181. -/
noncomputable def e181x3800 : Entry :=
  ⟨((1500,-2160,-675),(-675,-1200,2340),(2160,1125,1200)),0,0,111⟩
/-- Rotation entry 3801 in the panel certificates modulo 181. -/
noncomputable def e181x3801 : Entry :=
  ⟨((2340,-1200,675),(675,2160,1500),(-1200,-1125,2160)),0,0,112⟩
/-- Rotation entry 3802 in the panel certificates modulo 181. -/
noncomputable def e181x3802 : Entry :=
  ⟨((2340,675,1200),(-1200,2160,1125),(-675,-1500,2160)),0,0,113⟩
/-- Rotation entry 3803 in the panel certificates modulo 181. -/
noncomputable def e181x3803 : Entry :=
  ⟨((1125,-2160,-1200),(-2160,-1500,675),(1200,-675,2340)),0,0,115⟩
/-- Rotation entry 3804 in the panel certificates modulo 181. -/
noncomputable def e181x3804 : Entry :=
  ⟨((1125,-1200,2160),(1200,2340,675),(2160,-675,-1500)),0,0,116⟩
/-- Rotation entry 3805 in the panel certificates modulo 181. -/
noncomputable def e181x3805 : Entry :=
  ⟨((2160,675,1500),(1125,1200,-2160),(1200,-2340,-675)),0,0,117⟩
/-- Rotation entry 3806 in the panel certificates modulo 181. -/
noncomputable def e181x3806 : Entry :=
  ⟨((1200,675,-2340),(-1125,-2160,-1200),(2160,-1500,675)),0,0,118⟩
/-- Rotation entry 3807 in the panel certificates modulo 181. -/
noncomputable def e181x3807 : Entry :=
  ⟨((2475,-900,660),(-900,-660,2475),(-660,-2475,-900)),0,0,119⟩
/-- Rotation entry 3808 in the panel certificates modulo 181. -/
noncomputable def e181x3808 : Entry :=
  ⟨((900,-2475,-660),(-2475,-660,-900),(-660,-900,2475)),0,0,120⟩
/-- Rotation entry 3809 in the panel certificates modulo 181. -/
noncomputable def e181x3809 : Entry := ⟨((2475,-660,-900),(900,2475,660),(-660,900,-2475)),0,0,121⟩
/-- Rotation entry 3810 in the panel certificates modulo 181. -/
noncomputable def e181x3810 : Entry := ⟨((660,-2475,-900),(900,-660,2475),(2475,900,-660)),0,0,122⟩
/-- Rotation entry 3811 in the panel certificates modulo 181. -/
noncomputable def e181x3811 : Entry :=
  ⟨((2160,675,-1500),(1125,1200,2160),(-1200,2340,-675)),0,0,123⟩
/-- Rotation entry 3812 in the panel certificates modulo 181. -/
noncomputable def e181x3812 : Entry :=
  ⟨((2160,-1500,-675),(-1125,-2160,1200),(-1200,-675,-2340)),0,0,124⟩
/-- Rotation entry 3813 in the panel certificates modulo 181. -/
noncomputable def e181x3813 : Entry :=
  ⟨((1200,-675,-2340),(-1125,2160,-1200),(-2160,-1500,-675)),0,0,125⟩
/-- Rotation entry 3814 in the panel certificates modulo 181. -/
noncomputable def e181x3814 : Entry :=
  ⟨((1125,-1200,-2160),(-2160,675,-1500),(-1200,-2340,675)),0,0,126⟩
/-- Rotation entry 3815 in the panel certificates modulo 181. -/
noncomputable def e181x3815 : Entry :=
  ⟨((2340,675,-1200),(-675,-1500,-2160),(-1200,2160,-1125)),0,0,127⟩
/-- Rotation entry 3816 in the panel certificates modulo 181. -/
noncomputable def e181x3816 : Entry :=
  ⟨((2160,-1200,-1125),(-1500,-675,-2160),(-675,-2340,1200)),0,0,128⟩
/-- Rotation entry 3817 in the panel certificates modulo 181. -/
noncomputable def e181x3817 : Entry :=
  ⟨((1500,-2160,675),(675,1200,2340),(2160,1125,-1200)),0,0,129⟩
/-- Rotation entry 3818 in the panel certificates modulo 181. -/
noncomputable def e181x3818 : Entry :=
  ⟨((-1200,-1125,-2160),(675,2160,-1500),(2340,-1200,-675)),0,0,130⟩
/-- Rotation entry 3819 in the panel certificates modulo 181. -/
noncomputable def e181x3819 : Entry :=
  ⟨((2160,-1125,1200),(-1500,-2160,675),(675,-1200,-2340)),0,0,132⟩
/-- Rotation entry 3820 in the panel certificates modulo 181. -/
noncomputable def e181x3820 : Entry :=
  ⟨((1500,-675,-2160),(-2160,-1200,-1125),(675,-2340,1200)),0,0,133⟩
/-- Rotation entry 3821 in the panel certificates modulo 181. -/
noncomputable def e181x3821 : Entry :=
  ⟨((-555,-2340,-1260),(-1260,1365,-1980),(2340,180,-1365)),0,0,135⟩
/-- Rotation entry 3822 in the panel certificates modulo 181. -/
noncomputable def e181x3822 : Entry :=
  ⟨((555,1260,-2340),(-2340,1365,180),(1260,1980,1365)),0,0,136⟩
/-- Rotation entry 3823 in the panel certificates modulo 181. -/
noncomputable def e181x3823 : Entry :=
  ⟨((555,-2340,-1260),(1260,1365,-1980),(2340,-180,1365)),0,0,138⟩
/-- Rotation entry 3824 in the panel certificates modulo 181. -/
noncomputable def e181x3824 : Entry :=
  ⟨((1365,-2340,-180),(1260,555,2340),(-1980,-1260,1365)),0,0,139⟩
/-- Rotation entry 3825 in the panel certificates modulo 181. -/
noncomputable def e181x3825 : Entry :=
  ⟨((1365,-1260,1980),(-2340,-555,1260),(-180,-2340,-1365)),0,0,140⟩
/-- Rotation entry 3826 in the panel certificates modulo 181. -/
noncomputable def e181x3826 : Entry :=
  ⟨((2340,1260,555),(-180,1365,-2340),(1365,-1980,-1260)),0,0,141⟩
/-- Rotation entry 3827 in the panel certificates modulo 181. -/
noncomputable def e181x3827 : Entry :=
  ⟨((1260,2340,-555),(-1980,1365,1260),(1365,-180,2340)),0,0,142⟩
/-- Rotation entry 3828 in the panel certificates modulo 181. -/
noncomputable def e181x3828 : Entry :=
  ⟨((1365,180,-2340),(-1980,-1365,-1260),(-1260,2340,-555)),0,0,143⟩
/-- Rotation entry 3829 in the panel certificates modulo 181. -/
noncomputable def e181x3829 : Entry :=
  ⟨((2340,-1260,-555),(-1365,-1980,-1260),(-180,-1365,2340)),0,0,144⟩
/-- Rotation entry 3830 in the panel certificates modulo 181. -/
noncomputable def e181x3830 : Entry :=
  ⟨((2340,-555,1260),(180,-2340,-1365),(-1365,-1260,1980)),0,0,145⟩
/-- Rotation entry 3831 in the panel certificates modulo 181. -/
noncomputable def e181x3831 : Entry :=
  ⟨((1980,-1260,1365),(-1260,555,2340),(1365,2340,180)),0,0,146⟩
/-- Rotation entry 3832 in the panel certificates modulo 181. -/
noncomputable def e181x3832 : Entry :=
  ⟨((-180,2340,-1365),(-1365,-1260,-1980),(2340,-555,-1260)),0,0,147⟩
/-- Rotation entry 3833 in the panel certificates modulo 181. -/
noncomputable def e181x3833 : Entry :=
  ⟨((1365,2340,-180),(-1260,555,-2340),(1980,-1260,-1365)),0,0,148⟩
/-- Rotation entry 3834 in the panel certificates modulo 181. -/
noncomputable def e181x3834 : Entry :=
  ⟨((1260,-2340,-555),(-1365,-180,-2340),(1980,1365,-1260)),0,0,149⟩
/-- Rotation entry 3835 in the panel certificates modulo 181. -/
noncomputable def e181x3835 : Entry :=
  ⟨((2340,-1260,555),(-1365,-1980,1260),(180,1365,2340)),0,0,150⟩
/-- Rotation entry 3836 in the panel certificates modulo 181. -/
noncomputable def e181x3836 : Entry :=
  ⟨((1365,-1980,1260),(180,-1365,-2340),(2340,1260,-555)),0,0,151⟩
/-- Rotation entry 3837 in the panel certificates modulo 181. -/
noncomputable def e181x3837 : Entry :=
  ⟨((1980,-1365,1260),(-1365,180,2340),(1260,2340,555)),0,0,152⟩
/-- Rotation entry 3838 in the panel certificates modulo 181. -/
noncomputable def e181x3838 : Entry :=
  ⟨((1365,-2340,180),(-1260,-555,2340),(-1980,-1260,-1365)),0,0,153⟩
/-- Rotation entry 3839 in the panel certificates modulo 181. -/
noncomputable def e181x3839 : Entry :=
  ⟨((1365,-1260,-1980),(-180,-2340,1365),(2340,555,1260)),0,0,154⟩
/-- Rotation entry 3840 in the panel certificates modulo 181. -/
noncomputable def e181x3840 : Entry :=
  ⟨((555,-1260,-2340),(-1260,1980,-1365),(2340,1365,-180)),0,0,155⟩
/-- Rotation entry 3841 in the panel certificates modulo 181. -/
noncomputable def e181x3841 : Entry :=
  ⟨((1260,1365,1980),(-555,2340,-1260),(2340,-180,-1365)),0,0,156⟩
/-- Rotation entry 3842 in the panel certificates modulo 181. -/
noncomputable def e181x3842 : Entry :=
  ⟨((1260,-1365,-1980),(-2340,-180,-1365),(555,2340,-1260)),0,0,157⟩
/-- Rotation entry 3843 in the panel certificates modulo 181. -/
noncomputable def e181x3843 : Entry :=
  ⟨((2340,-1365,180),(-555,-1260,-2340),(-1260,-1980,1365)),0,0,158⟩
/-- Rotation entry 3844 in the panel certificates modulo 181. -/
noncomputable def e181x3844 : Entry := ⟨((1620,-765,2040),(765,2580,360),(2040,-360,-1755)),0,0,159⟩
/-- Rotation entry 3845 in the panel certificates modulo 181. -/
noncomputable def e181x3845 : Entry :=
  ⟨((2580,-765,360),(-360,-2040,-1755),(-765,-1620,2040)),0,0,160⟩
/-- Rotation entry 3846 in the panel certificates modulo 181. -/
noncomputable def e181x3846 : Entry := ⟨((765,360,-2580),(-2040,1755,-360),(1620,2040,765)),0,0,162⟩
/-- Rotation entry 3847 in the panel certificates modulo 181. -/
noncomputable def e181x3847 : Entry :=
  ⟨((1620,-2040,-765),(-2040,-1755,360),(765,-360,2580)),0,0,163⟩
/-- Rotation entry 3848 in the panel certificates modulo 181. -/
noncomputable def e181x3848 : Entry := ⟨((765,-2040,-1620),(360,1755,-2040),(2580,360,765)),0,0,164⟩
/-- Rotation entry 3849 in the panel certificates modulo 181. -/
noncomputable def e181x3849 : Entry :=
  ⟨((2580,765,-360),(765,-1620,2040),(360,-2040,-1755)),0,0,165⟩
/-- Rotation entry 3850 in the panel certificates modulo 181. -/
noncomputable def e181x3850 : Entry := ⟨((2040,360,1755),(-765,2580,360),(1620,765,-2040)),0,0,166⟩
/-- Rotation entry 3851 in the panel certificates modulo 181. -/
noncomputable def e181x3851 : Entry := ⟨((765,-2580,360),(1620,765,2040),(2040,360,-1755)),0,0,167⟩
/-- Rotation entry 3852 in the panel certificates modulo 181. -/
noncomputable def e181x3852 : Entry :=
  ⟨((1620,2040,-765),(-2040,1755,360),(-765,-360,-2580)),0,0,168⟩
/-- Rotation entry 3853 in the panel certificates modulo 181. -/
noncomputable def e181x3853 : Entry := ⟨((2040,1755,360),(-765,360,2580),(-1620,2040,-765)),0,0,169⟩
/-- Rotation entry 3854 in the panel certificates modulo 181. -/
noncomputable def e181x3854 : Entry :=
  ⟨((1755,-2040,360),(-360,-765,-2580),(-2040,-1620,765)),0,0,171⟩
/-- Rotation entry 3855 in the panel certificates modulo 181. -/
noncomputable def e181x3855 : Entry :=
  ⟨((2040,765,-1620),(-1755,360,-2040),(360,-2580,-765)),0,0,172⟩
/-- Rotation entry 3856 in the panel certificates modulo 181. -/
noncomputable def e181x3856 : Entry :=
  ⟨((1755,-2040,-360),(-2040,-1620,-765),(360,765,-2580)),0,0,173⟩
/-- Rotation entry 3857 in the panel certificates modulo 181. -/
noncomputable def e181x3857 : Entry := ⟨((1755,360,2040),(-2040,765,1620),(-360,-2580,765)),0,0,174⟩
/-- Rotation entry 3858 in the panel certificates modulo 181. -/
noncomputable def e181x3858 : Entry :=
  ⟨((1755,2040,360),(-360,765,-2580),(2040,-1620,-765)),0,0,176⟩
/-- Rotation entry 3859 in the panel certificates modulo 181. -/
noncomputable def e181x3859 : Entry :=
  ⟨((2040,-1620,765),(-1755,-2040,360),(-360,765,2580)),0,0,178⟩
/-- Rotation entry 3860 in the panel certificates modulo 181. -/
noncomputable def e181x3860 : Entry :=
  ⟨((-765,-1620,-2040),(360,2040,-1755),(2580,-765,-360)),0,0,179⟩
/-- Rotation entry 3861 in the panel certificates modulo 181. -/
noncomputable def e181x3861 : Entry :=
  ⟨((360,-1755,-2040),(-2580,360,-765),(765,2040,-1620)),0,0,180⟩
/-- Rotation entry 3862 in the panel certificates modulo 181. -/
noncomputable def e181x3862 : Entry := ⟨((2580,765,360),(360,-2040,1755),(765,-1620,-2040)),0,0,182⟩
/-- Rotation entry 3863 in the panel certificates modulo 181. -/
noncomputable def e181x3863 : Entry :=
  ⟨((1705,-1810,1090),(-710,-1810,-1895),(1990,905,-1610)),3,0,11⟩
/-- Rotation entry 3864 in the panel certificates modulo 181. -/
noncomputable def e181x3864 : Entry :=
  ⟨((-250,-1550,-2215),(-2590,775,-250),(775,2090,-1550)),3,0,36⟩
/-- Rotation entry 3865 in the panel certificates modulo 181. -/
noncomputable def e181x3865 : Entry :=
  ⟨((-670,-2615,290),(-490,-170,-2665),(2585,-710,-430)),3,0,42⟩
/-- Rotation entry 3866 in the panel certificates modulo 181. -/
noncomputable def e181x3866 : Entry :=
  ⟨((1610,-590,2105),(-1790,1145,1690),(1255,2390,-290)),3,0,46⟩
/-- Rotation entry 3867 in the panel certificates modulo 181. -/
noncomputable def e181x3867 : Entry :=
  ⟨((1255,290,-2390),(-1610,2105,-590),(-1790,-1690,-1145)),3,0,48⟩
/-- Rotation entry 3868 in the panel certificates modulo 181. -/
noncomputable def e181x3868 : Entry :=
  ⟨((1970,-110,1865),(-535,-2630,410),(1790,-665,-1930)),3,0,51⟩
/-- Rotation entry 3869 in the panel certificates modulo 181. -/
noncomputable def e181x3869 : Entry :=
  ⟨((1790,-1970,-535),(-1930,-1865,410),(665,-110,2630)),3,0,55⟩
/-- Rotation entry 3870 in the panel certificates modulo 181. -/
noncomputable def e181x3870 : Entry := ⟨((410,-2375,1250),(-1250,950,2215),(2375,910,950)),3,0,62⟩
/-- Rotation entry 3871 in the panel certificates modulo 181. -/
noncomputable def e181x3871 : Entry :=
  ⟨((2105,-290,-1690),(590,-2390,1145),(-1610,-1255,-1790)),3,0,66⟩
/-- Rotation entry 3872 in the panel certificates modulo 181. -/
noncomputable def e181x3872 : Entry :=
  ⟨((-215,-1150,-2450),(-2650,-410,425),(550,-2425,1090)),3,0,72⟩
/-- Rotation entry 3873 in the panel certificates modulo 181. -/
noncomputable def e181x3873 : Entry := ⟨((1510,-2215,430),(730,-10,-2615),(2135,1570,590)),3,0,86⟩
/-- Rotation entry 3874 in the panel certificates modulo 181. -/
noncomputable def e181x3874 : Entry :=
  ⟨((950,-1250,-2215),(-910,-2375,950),(2375,-410,1250)),3,0,87⟩
/-- Rotation entry 3875 in the panel certificates modulo 181. -/
noncomputable def e181x3875 : Entry :=
  ⟨((410,-425,-2650),(-1150,-2450,215),(-2425,1090,-550)),3,0,95⟩
/-- Rotation entry 3876 in the panel certificates modulo 181. -/
noncomputable def e181x3876 : Entry := ⟨((1510,1865,1270),(985,830,-2390),(2030,-1790,215)),3,0,109⟩
/-- Rotation entry 3877 in the panel certificates modulo 181. -/
noncomputable def e181x3877 : Entry := ⟨((2390,985,830),(215,-2030,1790),(-1270,1510,1865)),3,0,114⟩
/-- Rotation entry 3878 in the panel certificates modulo 181. -/
noncomputable def e181x3878 : Entry :=
  ⟨((2410,-1015,730),(-1130,-1090,2215),(535,2270,1390)),3,0,131⟩
/-- Rotation entry 3879 in the panel certificates modulo 181. -/
noncomputable def e181x3879 : Entry := ⟨((-710,170,-2615),(430,-2665,-290),(2585,490,-670)),3,0,134⟩
/-- Rotation entry 3880 in the panel certificates modulo 181. -/
noncomputable def e181x3880 : Entry :=
  ⟨((1390,-2215,730),(535,1130,2410),(-2270,-1090,1015)),3,0,170⟩
/-- Rotation entry 3881 in the panel certificates modulo 181. -/
noncomputable def e181x3881 : Entry :=
  ⟨((2185,-1330,910),(-1610,-1735,1330),(70,1610,2185)),3,0,175⟩
/-- Rotation entry 3882 in the panel certificates modulo 181. -/
noncomputable def e181x3882 : Entry :=
  ⟨((1705,-2110,-110),(310,110,2695),(-2090,-1705,310)),3,0,177⟩
/-- Rotation entry 3883 in the panel certificates modulo 181. -/
noncomputable def e181x3883 : Entry := ⟨((110,310,-2695),(-2110,1705,110),(1705,2090,310)),3,0,181⟩
/-- Rotation entry 3884 in the panel certificates modulo 181. -/
noncomputable def e181x3884 : Entry := ⟨((2700,-171,228),(0,2172,1629),(285,1620,-2160)),0,6,17⟩
/-- Rotation entry 3885 in the panel certificates modulo 181. -/
noncomputable def e181x3885 : Entry := ⟨((2160,795,1440),(-1125,2448,336),(1200,864,-2277)),0,6,19⟩
/-- Rotation entry 3886 in the panel certificates modulo 181. -/
noncomputable def e181x3886 : Entry := ⟨((2160,-285,-1620),(675,2592,444),(-1500,756,-2133)),0,6,22⟩
/-- Rotation entry 3887 in the panel certificates modulo 181. -/
noncomputable def e181x3887 : Entry :=
  ⟨((1440,-1635,-1620),(-660,-2124,1557),(2205,432,1524)),0,6,24⟩
/-- Rotation entry 3888 in the panel certificates modulo 181. -/
noncomputable def e181x3888 : Entry :=
  ⟨((1200,-1467,-1944),(-1125,-2256,1008),(-2160,360,-1605)),0,6,37⟩
/-- Rotation entry 3889 in the panel certificates modulo 181. -/
noncomputable def e181x3889 : Entry :=
  ⟨((1440,1851,-1368),(315,1440,2280),(-2280,1368,-549)),0,6,57⟩
/-- Rotation entry 3890 in the panel certificates modulo 181. -/
noncomputable def e181x3890 : Entry :=
  ⟨((1635,-432,-2124),(1440,2205,660),(-1620,1524,-1557)),0,6,59⟩
/-- Rotation entry 3891 in the panel certificates modulo 181. -/
noncomputable def e181x3891 : Entry :=
  ⟨((-315,2280,-1440),(-1440,-1368,-1851),(2280,-549,-1368)),0,6,61⟩
/-- Rotation entry 3892 in the panel certificates modulo 181. -/
noncomputable def e181x3892 : Entry :=
  ⟨((2475,12,-1116),(-900,-1584,-2013),(660,-2205,1440)),0,6,65⟩
/-- Rotation entry 3893 in the panel certificates modulo 181. -/
noncomputable def e181x3893 : Entry :=
  ⟨((1200,-2196,1053),(-675,828,2496),(-2340,-1365,-180)),0,6,137⟩
/-- Rotation entry 3894 in the panel certificates modulo 181. -/
noncomputable def e181x3894 : Entry :=
  ⟨((1605,-1512,-1584),(-360,1755,-2040),(-2160,-1416,-837)),0,6,161⟩
/-- Rotation entry 3895 in the panel certificates modulo 181. -/
noncomputable def e181x3895 : Entry := ⟨((362,-1810,-1991),(-2534,-905,362),(905,-1810,1810)),2,3,0⟩
/-- Rotation entry 3896 in the panel certificates modulo 181. -/
noncomputable def e181x3896 : Entry := ⟨((362,1810,-1991),(905,1810,1810),(-2534,905,362)),4,3,0⟩
/-- Rotation entry 3897 in the panel certificates modulo 181. -/
noncomputable def e181x3897 : Entry :=
  ⟨((285,1620,-2160),(-2160,1440,795),(-1620,-1635,-1440)),0,0,17⟩
/-- Rotation entry 3898 in the panel certificates modulo 181. -/
noncomputable def e181x3898 : Entry :=
  ⟨((-795,1440,-2160),(-1440,1635,1620),(2160,1620,285)),0,0,24⟩
/-- Rotation entry 3899 in the panel certificates modulo 181. -/
noncomputable def e181x3899 : Entry :=
  ⟨((795,2160,-1440),(-1440,1620,1635),(-2160,-285,-1620)),0,0,27⟩
/-- Rotation entry 3900 in the panel certificates modulo 181. -/
noncomputable def e181x3900 : Entry := ⟨((1635,-2160,-180),(2160,1605,360),(180,360,-2685)),0,0,29⟩
/-- Rotation entry 3901 in the panel certificates modulo 181. -/
noncomputable def e181x3901 : Entry := ⟨((2160,360,1605),(180,-2685,360),(1635,-180,-2160)),0,0,35⟩
/-- Rotation entry 3902 in the panel certificates modulo 181. -/
noncomputable def e181x3902 : Entry := ⟨((2160,360,-1605),(1635,-180,2160),(180,-2685,-360)),0,0,36⟩
/-- Rotation entry 3903 in the panel certificates modulo 181. -/
noncomputable def e181x3903 : Entry :=
  ⟨((-1635,-180,-2160),(-180,-2685,360),(2160,-360,-1605)),0,0,38⟩
/-- Rotation entry 3904 in the panel certificates modulo 181. -/
noncomputable def e181x3904 : Entry :=
  ⟨((1440,795,-2160),(1635,1440,1620),(-1620,2160,-285)),0,0,40⟩
/-- Rotation entry 3905 in the panel certificates modulo 181. -/
noncomputable def e181x3905 : Entry := ⟨((2715,0,0),(0,-2700,285),(0,-285,-2700)),0,0,53⟩
/-- Rotation entry 3906 in the panel certificates modulo 181. -/
noncomputable def e181x3906 : Entry :=
  ⟨((-315,-1440,-2280),(-2520,-660,765),(-960,2205,-1260)),0,0,57⟩
/-- Rotation entry 3907 in the panel certificates modulo 181. -/
noncomputable def e181x3907 : Entry := ⟨((1440,-2205,-660),(2280,1260,765),(315,960,-2520)),0,0,58⟩
/-- Rotation entry 3908 in the panel certificates modulo 181. -/
noncomputable def e181x3908 : Entry :=
  ⟨((-315,960,-2520),(-2280,1260,765),(-1440,-2205,-660)),0,0,59⟩
/-- Rotation entry 3909 in the panel certificates modulo 181. -/
noncomputable def e181x3909 : Entry := ⟨((-765,660,-2520),(-1260,2205,960),(2280,1440,-315)),0,0,66⟩
/-- Rotation entry 3910 in the panel certificates modulo 181. -/
noncomputable def e181x3910 : Entry := ⟨((765,2280,-1260),(-660,1440,2205),(-2520,315,-960)),0,0,69⟩
/-- Rotation entry 3911 in the panel certificates modulo 181. -/
noncomputable def e181x3911 : Entry := ⟨((1260,-960,2205),(765,2520,660),(2280,-315,-1440)),0,0,70⟩
/-- Rotation entry 3912 in the panel certificates modulo 181. -/
noncomputable def e181x3912 : Entry := ⟨((1440,-315,-2280),(-660,2520,-765),(2205,960,1260)),0,0,79⟩
/-- Rotation entry 3913 in the panel certificates modulo 181. -/
noncomputable def e181x3913 : Entry := ⟨((960,2520,315),(1260,-765,2280),(2205,-660,-1440)),0,0,84⟩
/-- Rotation entry 3914 in the panel certificates modulo 181. -/
noncomputable def e181x3914 : Entry :=
  ⟨((-765,1260,-2280),(2520,960,-315),(660,-2205,-1440)),0,0,91⟩
/-- Rotation entry 3915 in the panel certificates modulo 181. -/
noncomputable def e181x3915 : Entry :=
  ⟨((1440,-660,-2205),(-2280,-765,-1260),(315,-2520,960)),0,0,96⟩
/-- Rotation entry 3916 in the panel certificates modulo 181. -/
noncomputable def e181x3916 : Entry :=
  ⟨((2280,-1260,765),(-1440,-2205,660),(315,-960,-2520)),0,0,97⟩
/-- Rotation entry 3917 in the panel certificates modulo 181. -/
noncomputable def e181x3917 : Entry :=
  ⟨((-1440,-660,-2205),(-315,-2520,960),(2280,-765,-1260)),0,0,101⟩
/-- Rotation entry 3918 in the panel certificates modulo 181. -/
noncomputable def e181x3918 : Entry := ⟨((2475,660,-900),(900,-2475,660),(660,900,2475)),0,0,104⟩
/-- Rotation entry 3919 in the panel certificates modulo 181. -/
noncomputable def e181x3919 : Entry :=
  ⟨((1125,1200,-2160),(2160,675,1500),(-1200,2340,675)),0,0,117⟩
/-- Rotation entry 3920 in the panel certificates modulo 181. -/
noncomputable def e181x3920 : Entry :=
  ⟨((-1125,-2160,-1200),(-2160,1500,-675),(1200,675,-2340)),0,0,118⟩
/-- Rotation entry 3921 in the panel certificates modulo 181. -/
noncomputable def e181x3921 : Entry :=
  ⟨((2340,675,-1200),(1200,-2160,1125),(675,1500,2160)),0,0,127⟩
/-- Rotation entry 3922 in the panel certificates modulo 181. -/
noncomputable def e181x3922 : Entry :=
  ⟨((675,2160,-1500),(-2340,1200,675),(-1200,-1125,-2160)),0,0,130⟩
/-- Rotation entry 3923 in the panel certificates modulo 181. -/
noncomputable def e181x3923 : Entry :=
  ⟨((-675,2160,-1500),(-2340,-1200,-675),(1200,-1125,-2160)),0,0,131⟩
/-- Rotation entry 3924 in the panel certificates modulo 181. -/
noncomputable def e181x3924 : Entry :=
  ⟨((1200,2160,-1125),(-675,1500,2160),(-2340,675,-1200)),0,0,134⟩
/-- Rotation entry 3925 in the panel certificates modulo 181. -/
noncomputable def e181x3925 : Entry :=
  ⟨((2340,-180,1365),(-555,2340,1260),(1260,1365,-1980)),0,0,138⟩
/-- Rotation entry 3926 in the panel certificates modulo 181. -/
noncomputable def e181x3926 : Entry :=
  ⟨((-1365,180,-2340),(-1260,-2340,555),(1980,-1365,-1260)),0,0,142⟩
/-- Rotation entry 3927 in the panel certificates modulo 181. -/
noncomputable def e181x3927 : Entry :=
  ⟨((180,-2340,-1365),(2340,-555,1260),(1365,1260,-1980)),0,0,145⟩
/-- Rotation entry 3928 in the panel certificates modulo 181. -/
noncomputable def e181x3928 : Entry :=
  ⟨((-1365,-180,-2340),(1260,-2340,-555),(1980,1365,-1260)),0,0,149⟩
/-- Rotation entry 3929 in the panel certificates modulo 181. -/
noncomputable def e181x3929 : Entry :=
  ⟨((-555,-1260,-2340),(-2340,1365,-180),(1260,1980,-1365)),0,0,158⟩
/-- Rotation entry 3930 in the panel certificates modulo 181. -/
noncomputable def e181x3930 : Entry :=
  ⟨((-1620,765,-2040),(765,2580,360),(2040,-360,-1755)),0,0,159⟩
/-- Rotation entry 3931 in the panel certificates modulo 181. -/
noncomputable def e181x3931 : Entry :=
  ⟨((-360,-2040,-1755),(2580,-765,360),(765,1620,-2040)),0,0,160⟩
/-- Rotation entry 3932 in the panel certificates modulo 181. -/
noncomputable def e181x3932 : Entry :=
  ⟨((-765,360,-2580),(-1620,2040,765),(2040,1755,-360)),0,0,163⟩
/-- Rotation entry 3933 in the panel certificates modulo 181. -/
noncomputable def e181x3933 : Entry :=
  ⟨((-2040,360,-1755),(765,2580,-360),(1620,-765,-2040)),0,0,170⟩
/-- Rotation entry 3934 in the panel certificates modulo 181. -/
noncomputable def e181x3934 : Entry := ⟨((1755,-2040,360),(360,765,2580),(-2040,-1620,765)),0,0,171⟩
/-- Rotation entry 3935 in the panel certificates modulo 181. -/
noncomputable def e181x3935 : Entry :=
  ⟨((-1755,-360,-2040),(-360,-2580,765),(2040,-765,-1620)),0,0,174⟩
/-- Rotation entry 3936 in the panel certificates modulo 181. -/
noncomputable def e181x3936 : Entry :=
  ⟨((-360,2580,-765),(-2040,-765,-1620),(1755,-360,-2040)),0,0,175⟩
/-- Rotation entry 3937 in the panel certificates modulo 181. -/
noncomputable def e181x3937 : Entry :=
  ⟨((765,2040,-1620),(-360,1755,2040),(-2580,360,-765)),0,0,180⟩
/-- Rotation entry 3938 in the panel certificates modulo 181. -/
noncomputable def e181x3938 : Entry :=
  ⟨((-360,-1755,-2040),(-2580,-360,765),(765,-2040,1620)),0,0,181⟩
/-- Rotation entry 3939 in the panel certificates modulo 181. -/
noncomputable def e181x3939 : Entry :=
  ⟨((1790,1495,-1390),(-1990,1690,-745),(455,1510,2210)),3,0,16⟩
/-- Rotation entry 3940 in the panel certificates modulo 181. -/
noncomputable def e181x3940 : Entry :=
  ⟨((-425,-1090,-2450),(-2650,550,215),(410,2425,-1150)),3,0,32⟩
/-- Rotation entry 3941 in the panel certificates modulo 181. -/
noncomputable def e181x3941 : Entry :=
  ⟨((1790,-1145,-1690),(1610,-590,2105),(-1255,-2390,290)),3,0,46⟩
/-- Rotation entry 3942 in the panel certificates modulo 181. -/
noncomputable def e181x3942 : Entry :=
  ⟨((-535,-2630,410),(1970,-110,1865),(1790,-665,-1930)),3,0,51⟩
/-- Rotation entry 3943 in the panel certificates modulo 181. -/
noncomputable def e181x3943 : Entry :=
  ⟨((935,-2210,-1270),(-2110,-1430,935),(1430,-665,2210)),3,0,67⟩
/-- Rotation entry 3944 in the panel certificates modulo 181. -/
noncomputable def e181x3944 : Entry :=
  ⟨((730,-10,-2615),(-2135,-1570,-590),(1510,-2215,430)),3,0,86⟩
/-- Rotation entry 3945 in the panel certificates modulo 181. -/
noncomputable def e181x3945 : Entry := ⟨((2215,-1510,430),(1570,2135,-590),(10,-730,-2615)),3,0,99⟩
/-- Rotation entry 3946 in the panel certificates modulo 181. -/
noncomputable def e181x3946 : Entry :=
  ⟨((-1250,-2215,-950),(-410,1250,-2375),(2375,-950,-910)),3,0,100⟩
/-- Rotation entry 3947 in the panel certificates modulo 181. -/
noncomputable def e181x3947 : Entry := ⟨((2470,665,910),(-910,2470,665),(665,910,-2470)),3,0,106⟩
/-- Rotation entry 3948 in the panel certificates modulo 181. -/
noncomputable def e181x3948 : Entry :=
  ⟨((2410,-730,1015),(1130,2215,-1090),(535,-1390,-2270)),3,0,108⟩
/-- Rotation entry 3949 in the panel certificates modulo 181. -/
noncomputable def e181x3949 : Entry :=
  ⟨((985,830,-2390),(1510,1865,1270),(-2030,1790,-215)),3,0,109⟩
/-- Rotation entry 3950 in the panel certificates modulo 181. -/
noncomputable def e181x3950 : Entry := ⟨((1610,2170,-265),(-470,665,2590),(2135,-1490,770)),3,0,113⟩
/-- Rotation entry 3951 in the panel certificates modulo 181. -/
noncomputable def e181x3951 : Entry :=
  ⟨((1270,-1510,-1865),(-2390,-985,-830),(-215,2030,-1790)),3,0,114⟩
/-- Rotation entry 3952 in the panel certificates modulo 181. -/
noncomputable def e181x3952 : Entry := ⟨((770,2410,-985),(-2585,830,10),(-310,-935,-2530)),3,0,137⟩
/-- Rotation entry 3953 in the panel certificates modulo 181. -/
noncomputable def e181x3953 : Entry := ⟨((770,985,-2410),(-310,2530,935),(2585,10,830)),3,0,156⟩
/-- Rotation entry 3954 in the panel certificates modulo 181. -/
noncomputable def e181x3954 : Entry :=
  ⟨((1620,-1440,-1635),(-1524,-2205,432),(-1557,660,-2124)),0,3,19⟩
/-- Rotation entry 3955 in the panel certificates modulo 181. -/
noncomputable def e181x3955 : Entry := ⟨((2592,-675,444),(-756,-1500,2133),(285,2160,1620)),0,3,20⟩
/-- Rotation entry 3956 in the panel certificates modulo 181. -/
noncomputable def e181x3956 : Entry :=
  ⟨((864,-1200,-2277),(795,-2160,1440),(-2448,-1125,-336)),0,3,22⟩
/-- Rotation entry 3957 in the panel certificates modulo 181. -/
noncomputable def e181x3957 : Entry := ⟨((-180,-2685,-360),(-12,-360,2691),(2709,-180,-12)),0,3,37⟩
/-- Rotation entry 3958 in the panel certificates modulo 181. -/
noncomputable def e181x3958 : Entry := ⟨((171,-2700,-228),(2172,0,1629),(1620,285,-2160)),0,3,42⟩
/-- Rotation entry 3959 in the panel certificates modulo 181. -/
noncomputable def e181x3959 : Entry := ⟨((2520,-765,-660),(828,2580,171),(579,-360,2628)),0,3,56⟩
/-- Rotation entry 3960 in the panel certificates modulo 181. -/
noncomputable def e181x3960 : Entry :=
  ⟨((1827,1980,-336),(-960,1260,2205),(1764,-1365,1548)),0,3,61⟩
/-- Rotation entry 3961 in the panel certificates modulo 181. -/
noncomputable def e181x3961 : Entry :=
  ⟨((2013,-900,-1584),(-1116,-2475,-12),(1440,-660,2205)),0,3,62⟩
/-- Rotation entry 3962 in the panel certificates modulo 181. -/
noncomputable def e181x3962 : Entry :=
  ⟨((1980,-1365,1260),(-1848,-1260,1539),(-189,-1980,-1848)),0,3,152⟩
/-- Rotation entry 3963 in the panel certificates modulo 181. -/
noncomputable def e181x3963 : Entry :=
  ⟨((-396,-2685,-72),(-747,180,-2604),(2580,-360,-765)),0,3,161⟩
/-- Rotation entry 3964 in the panel certificates modulo 181. -/
noncomputable def e181x3964 : Entry := ⟨((-1354,1570,-1753),(950,2215,1250),(2153,10,-1654)),3,3,65⟩
/-- Rotation entry 3965 in the panel certificates modulo 181. -/
noncomputable def e181x3965 : Entry := ⟨((1022,2185,-1246),(950,910,2375),(-2329,1330,422)),3,3,74⟩
/-- Rotation entry 3966 in the panel certificates modulo 181. -/
noncomputable def e181x3966 : Entry := ⟨((730,2615,10),(-73,10,2714),(2614,-730,73)),3,3,76⟩
/-- Rotation entry 3967 in the panel certificates modulo 181. -/
noncomputable def e181x3967 : Entry := ⟨((0,0,-2715),(-1629,2172,0),(2172,1629,0)),0,4,0⟩
/-- Rotation entry 3968 in the panel certificates modulo 181. -/
noncomputable def e181x3968 : Entry := ⟨((2715,0,0),(0,-2172,-1629),(0,1629,-2172)),0,6,0⟩
/-- Rotation entry 3969 in the panel certificates modulo 181. -/
noncomputable def e181x3969 : Entry := ⟨((1991,1810,362),(362,-905,2534),(-1810,1810,905)),3,3,0⟩
/-- Rotation entry 3970 in the panel certificates modulo 181. -/
noncomputable def e181x3970 : Entry := ⟨((905,1810,1810),(-362,-1810,1991),(2534,-905,-362)),4,3,0⟩
/-- Rotation entry 3971 in the panel certificates modulo 181. -/
noncomputable def e181x3971 : Entry := ⟨((2160,180,-1635),(360,-2685,180),(-1605,-360,-2160)),0,0,3⟩
/-- Rotation entry 3972 in the panel certificates modulo 181. -/
noncomputable def e181x3972 : Entry :=
  ⟨((-285,2160,-1620),(-2160,795,1440),(1620,1440,1635)),0,0,14⟩
/-- Rotation entry 3973 in the panel certificates modulo 181. -/
noncomputable def e181x3973 : Entry :=
  ⟨((-285,1620,-2160),(1620,-1635,-1440),(2160,1440,795)),0,0,16⟩
/-- Rotation entry 3974 in the panel certificates modulo 181. -/
noncomputable def e181x3974 : Entry :=
  ⟨((1440,1635,-1620),(-795,-1440,-2160),(-2160,1620,-285)),0,0,26⟩
/-- Rotation entry 3975 in the panel certificates modulo 181. -/
noncomputable def e181x3975 : Entry := ⟨((2160,1605,360),(1635,-2160,-180),(-180,-360,2685)),0,0,29⟩
/-- Rotation entry 3976 in the panel certificates modulo 181. -/
noncomputable def e181x3976 : Entry :=
  ⟨((-180,-360,-2685),(-2160,-1605,360),(1635,-2160,180)),0,0,30⟩
/-- Rotation entry 3977 in the panel certificates modulo 181. -/
noncomputable def e181x3977 : Entry :=
  ⟨((1635,1440,1620),(-1440,-795,2160),(1620,-2160,285)),0,0,40⟩
/-- Rotation entry 3978 in the panel certificates modulo 181. -/
noncomputable def e181x3978 : Entry := ⟨((360,2160,-1605),(-2685,180,-360),(-180,1635,2160)),0,0,48⟩
/-- Rotation entry 3979 in the panel certificates modulo 181. -/
noncomputable def e181x3979 : Entry :=
  ⟨((-360,1605,-2160),(-2685,-360,180),(-180,2160,1635)),0,0,51⟩
/-- Rotation entry 3980 in the panel certificates modulo 181. -/
noncomputable def e181x3980 : Entry := ⟨((315,2520,960),(-2280,765,-1260),(1440,660,-2205)),0,0,55⟩
/-- Rotation entry 3981 in the panel certificates modulo 181. -/
noncomputable def e181x3981 : Entry := ⟨((315,2280,-1440),(-2520,765,660),(960,1260,2205)),0,0,56⟩
/-- Rotation entry 3982 in the panel certificates modulo 181. -/
noncomputable def e181x3982 : Entry :=
  ⟨((2280,765,-1260),(315,-2520,-960),(-1440,660,-2205)),0,0,62⟩
/-- Rotation entry 3983 in the panel certificates modulo 181. -/
noncomputable def e181x3983 : Entry :=
  ⟨((660,2205,-1440),(-765,-1260,-2280),(2520,-960,-315)),0,0,68⟩
/-- Rotation entry 3984 in the panel certificates modulo 181. -/
noncomputable def e181x3984 : Entry := ⟨((2520,960,-315),(660,-2205,-1440),(765,-1260,2280)),0,0,91⟩
/-- Rotation entry 3985 in the panel certificates modulo 181. -/
noncomputable def e181x3985 : Entry := ⟨((-765,2520,-660),(1260,960,2205),(2280,315,-1440)),0,0,93⟩
/-- Rotation entry 3986 in the panel certificates modulo 181. -/
noncomputable def e181x3986 : Entry := ⟨((-315,2280,1440),(-960,1260,-2205),(2520,765,-660)),0,0,95⟩
/-- Rotation entry 3987 in the panel certificates modulo 181. -/
noncomputable def e181x3987 : Entry :=
  ⟨((2520,-660,-765),(-960,-2205,-1260),(-315,1440,-2280)),0,0,98⟩
/-- Rotation entry 3988 in the panel certificates modulo 181. -/
noncomputable def e181x3988 : Entry := ⟨((-660,2475,-900),(900,-660,-2475),(2475,900,660)),0,0,103⟩
/-- Rotation entry 3989 in the panel certificates modulo 181. -/
noncomputable def e181x3989 : Entry :=
  ⟨((675,2160,1500),(2340,-1200,675),(1200,1125,-2160)),0,0,112⟩
/-- Rotation entry 3990 in the panel certificates modulo 181. -/
noncomputable def e181x3990 : Entry :=
  ⟨((-1200,675,-2340),(-1125,2160,1200),(2160,1500,-675)),0,0,115⟩
/-- Rotation entry 3991 in the panel certificates modulo 181. -/
noncomputable def e181x3991 : Entry :=
  ⟨((2160,675,1500),(-1125,-1200,2160),(1200,-2340,-675)),0,0,117⟩
/-- Rotation entry 3992 in the panel certificates modulo 181. -/
noncomputable def e181x3992 : Entry :=
  ⟨((675,2160,-1500),(-1200,-1125,-2160),(-2340,1200,675)),0,0,130⟩
/-- Rotation entry 3993 in the panel certificates modulo 181. -/
noncomputable def e181x3993 : Entry :=
  ⟨((-675,2340,-1200),(-1500,675,2160),(2160,1200,1125)),0,0,133⟩
/-- Rotation entry 3994 in the panel certificates modulo 181. -/
noncomputable def e181x3994 : Entry :=
  ⟨((2340,-675,1200),(675,-1500,-2160),(1200,2160,-1125)),0,0,134⟩
/-- Rotation entry 3995 in the panel certificates modulo 181. -/
noncomputable def e181x3995 : Entry :=
  ⟨((1260,1365,-1980),(555,-2340,-1260),(-2340,180,-1365)),0,0,138⟩
/-- Rotation entry 3996 in the panel certificates modulo 181. -/
noncomputable def e181x3996 : Entry :=
  ⟨((1260,555,2340),(1365,-2340,-180),(1980,1260,-1365)),0,0,139⟩
/-- Rotation entry 3997 in the panel certificates modulo 181. -/
noncomputable def e181x3997 : Entry :=
  ⟨((1365,-2340,180),(1980,1260,1365),(1260,555,-2340)),0,0,153⟩
/-- Rotation entry 3998 in the panel certificates modulo 181. -/
noncomputable def e181x3998 : Entry :=
  ⟨((765,2580,-360),(-2040,360,-1755),(-1620,765,2040)),0,0,170⟩
/-- Rotation entry 3999 in the panel certificates modulo 181. -/
noncomputable def e181x3999 : Entry :=
  ⟨((-360,-765,-2580),(1755,-2040,360),(2040,1620,-765)),0,0,171⟩
/-- Rotation entry 4000 in the panel certificates modulo 181. -/
noncomputable def e181x4000 : Entry :=
  ⟨((2040,-1620,765),(360,-765,-2580),(1755,2040,-360)),0,0,178⟩
/-- Rotation entry 4001 in the panel certificates modulo 181. -/
noncomputable def e181x4001 : Entry :=
  ⟨((360,2040,-1755),(-765,-1620,-2040),(-2580,765,360)),0,0,179⟩
/-- Rotation entry 4002 in the panel certificates modulo 181. -/
noncomputable def e181x4002 : Entry :=
  ⟨((2580,360,-765),(765,-2040,1620),(-360,-1755,-2040)),0,0,181⟩
/-- Rotation entry 4003 in the panel certificates modulo 181. -/
noncomputable def e181x4003 : Entry := ⟨((1610,905,1990),(-1895,1810,710),(1090,1810,-1705)),2,0,11⟩
/-- Rotation entry 4004 in the panel certificates modulo 181. -/
noncomputable def e181x4004 : Entry :=
  ⟨((1990,745,-1690),(-455,-2210,-1510),(-1790,1390,-1495)),2,0,19⟩
/-- Rotation entry 4005 in the panel certificates modulo 181. -/
noncomputable def e181x4005 : Entry := ⟨((2135,1610,-470),(770,-265,2590),(1490,-2170,-665)),2,0,22⟩
/-- Rotation entry 4006 in the panel certificates modulo 181. -/
noncomputable def e181x4006 : Entry := ⟨((2590,265,770),(-665,2170,1490),(-470,-1610,2135)),2,0,32⟩
/-- Rotation entry 4007 in the panel certificates modulo 181. -/
noncomputable def e181x4007 : Entry := ⟨((2590,775,-250),(775,-2090,1550),(250,-1550,-2215)),2,0,37⟩
/-- Rotation entry 4008 in the panel certificates modulo 181. -/
noncomputable def e181x4008 : Entry :=
  ⟨((290,-1255,-2390),(-2105,-1610,590),(1690,-1790,1145)),2,0,38⟩
/-- Rotation entry 4009 in the panel certificates modulo 181. -/
noncomputable def e181x4009 : Entry :=
  ⟨((-410,1150,-2425),(-425,-2450,-1090),(2650,-215,-550)),2,0,39⟩
/-- Rotation entry 4010 in the panel certificates modulo 181. -/
noncomputable def e181x4010 : Entry :=
  ⟨((1690,1990,-745),(-1495,1790,1390),(1510,-455,2210)),2,0,42⟩
/-- Rotation entry 4011 in the panel certificates modulo 181. -/
noncomputable def e181x4011 : Entry := ⟨((2470,490,-1015),(1015,-2030,1490),(490,1735,2030)),2,0,44⟩
/-- Rotation entry 4012 in the panel certificates modulo 181. -/
noncomputable def e181x4012 : Entry := ⟨((770,2585,310),(-2410,830,-935),(-985,-10,2530)),2,0,64⟩
/-- Rotation entry 4013 in the panel certificates modulo 181. -/
noncomputable def e181x4013 : Entry := ⟨((1495,1690,-1510),(1390,745,2210),(-1790,1990,455)),2,0,65⟩
/-- Rotation entry 4014 in the panel certificates modulo 181. -/
noncomputable def e181x4014 : Entry := ⟨((2615,-10,730),(-590,1570,2135),(430,2215,-1510)),2,0,70⟩
/-- Rotation entry 4015 in the panel certificates modulo 181. -/
noncomputable def e181x4015 : Entry := ⟨((665,2210,-1430),(1430,935,2110),(2210,-1270,-935)),2,0,72⟩
/-- Rotation entry 4016 in the panel certificates modulo 181. -/
noncomputable def e181x4016 : Entry :=
  ⟨((1990,-455,1790),(745,-2210,-1390),(1690,1510,-1495)),2,0,78⟩
/-- Rotation entry 4017 in the panel certificates modulo 181. -/
noncomputable def e181x4017 : Entry := ⟨((950,2375,910),(-2215,1250,-950),(1250,410,-2375)),2,0,80⟩
/-- Rotation entry 4018 in the panel certificates modulo 181. -/
noncomputable def e181x4018 : Entry :=
  ⟨((1430,-2110,-935),(-665,-1430,2210),(2210,935,1270)),2,0,83⟩
/-- Rotation entry 4019 in the panel certificates modulo 181. -/
noncomputable def e181x4019 : Entry :=
  ⟨((290,-1690,-2105),(-1255,1790,-1610),(2390,1145,-590)),2,0,86⟩
/-- Rotation entry 4020 in the panel certificates modulo 181. -/
noncomputable def e181x4020 : Entry :=
  ⟨((1390,-2210,-745),(-1790,-455,-1990),(1495,1510,-1690)),2,0,87⟩
/-- Rotation entry 4021 in the panel certificates modulo 181. -/
noncomputable def e181x4021 : Entry :=
  ⟨((665,2630,-110),(-1790,535,1970),(-1930,410,-1865)),2,0,100⟩
/-- Rotation entry 4022 in the panel certificates modulo 181. -/
noncomputable def e181x4022 : Entry := ⟨((710,2615,-170),(2585,-670,490),(430,-290,-2665)),2,0,109⟩
/-- Rotation entry 4023 in the panel certificates modulo 181. -/
noncomputable def e181x4023 : Entry :=
  ⟨((730,2410,-1015),(1390,535,2270),(-2215,1130,1090)),2,0,114⟩
/-- Rotation entry 4024 in the panel certificates modulo 181. -/
noncomputable def e181x4024 : Entry :=
  ⟨((770,2135,-1490),(-2590,470,-665),(-265,1610,2170)),2,0,116⟩
/-- Rotation entry 4025 in the panel certificates modulo 181. -/
noncomputable def e181x4025 : Entry :=
  ⟨((215,-1270,-2390),(-1790,-1865,830),(2030,-1510,985)),2,0,120⟩
/-- Rotation entry 4026 in the panel certificates modulo 181. -/
noncomputable def e181x4026 : Entry := ⟨((2470,910,665),(-665,2470,-910),(-910,665,2470)),2,0,121⟩
/-- Rotation entry 4027 in the panel certificates modulo 181. -/
noncomputable def e181x4027 : Entry :=
  ⟨((535,250,-2650),(-2350,-1225,-590),(-1250,2410,-25)),2,0,135⟩
/-- Rotation entry 4028 in the panel certificates modulo 181. -/
noncomputable def e181x4028 : Entry := ⟨((1225,250,-2410),(-590,2650,-25),(2350,535,1250)),2,0,161⟩
/-- Rotation entry 4029 in the panel certificates modulo 181. -/
noncomputable def e181x4029 : Entry :=
  ⟨((70,-1610,-2185),(-1610,1735,-1330),(2185,1330,-910)),2,0,174⟩
/-- Rotation entry 4030 in the panel certificates modulo 181. -/
noncomputable def e181x4030 : Entry :=
  ⟨((730,2215,-1390),(1015,1090,2270),(-2410,1130,535)),2,0,177⟩
/-- Rotation entry 4031 in the panel certificates modulo 181. -/
noncomputable def e181x4031 : Entry :=
  ⟨((1635,2160,-180),(1152,-675,2364),(1836,-1500,-1323)),0,3,43⟩
/-- Rotation entry 4032 in the panel certificates modulo 181. -/
noncomputable def e181x4032 : Entry :=
  ⟨((2364,675,-1152),(-1323,1500,-1836),(180,2160,1635)),0,3,46⟩
/-- Rotation entry 4033 in the panel certificates modulo 181. -/
noncomputable def e181x4033 : Entry :=
  ⟨((2592,-795,144),(-744,-2160,1467),(-315,-1440,-2280)),0,3,57⟩
/-- Rotation entry 4034 in the panel certificates modulo 181. -/
noncomputable def e181x4034 : Entry := ⟨((1440,660,2205),(1116,-2475,12),(2013,900,-1584)),0,3,101⟩
/-- Rotation entry 4035 in the panel certificates modulo 181. -/
noncomputable def e181x4035 : Entry :=
  ⟨((1467,360,-2256),(-1200,-2160,-1125),(1944,-1605,1008)),0,3,108⟩
/-- Rotation entry 4036 in the panel certificates modulo 181. -/
noncomputable def e181x4036 : Entry :=
  ⟨((-963,2280,-1116),(-2340,-1260,-555),(984,-765,-2412)),0,3,141⟩
/-- Rotation entry 4037 in the panel certificates modulo 181. -/
noncomputable def e181x4037 : Entry :=
  ⟨((782,935,-2426),(-2530,-310,-935),(599,-2530,-782)),2,3,140⟩
/-- Rotation entry 4038 in the panel certificates modulo 181. -/
noncomputable def e181x4038 : Entry :=
  ⟨((-1635,1620,-1440),(-1440,-2160,-795),(1620,-285,-2160)),0,0,32⟩
/-- Rotation entry 4039 in the panel certificates modulo 181. -/
noncomputable def e181x4039 : Entry :=
  ⟨((-1440,2160,-795),(1635,1620,1440),(1620,285,-2160)),0,0,42⟩
/-- Rotation entry 4040 in the panel certificates modulo 181. -/
noncomputable def e181x4040 : Entry :=
  ⟨((-765,2280,-1260),(-2520,-315,960),(-660,-1440,-2205)),0,0,64⟩
/-- Rotation entry 4041 in the panel certificates modulo 181. -/
noncomputable def e181x4041 : Entry :=
  ⟨((315,1440,-2280),(960,-2205,-1260),(-2520,-660,-765)),0,0,99⟩
/-- Rotation entry 4042 in the panel certificates modulo 181. -/
noncomputable def e181x4042 : Entry :=
  ⟨((2340,-675,-1200),(1200,2160,1125),(-675,1500,-2160)),0,0,108⟩
/-- Rotation entry 4043 in the panel certificates modulo 181. -/
noncomputable def e181x4043 : Entry :=
  ⟨((-555,1260,-2340),(-1260,1980,1365),(-2340,-1365,-180)),0,0,137⟩
/-- Rotation entry 4044 in the panel certificates modulo 181. -/
noncomputable def e181x4044 : Entry :=
  ⟨((2340,1260,555),(1365,-1980,-1260),(-180,1365,-2340)),0,0,141⟩
/-- Rotation entry 4045 in the panel certificates modulo 181. -/
noncomputable def e181x4045 : Entry :=
  ⟨((180,-1365,-2340),(1365,-1980,1260),(2340,1260,-555)),0,0,151⟩
/-- Rotation entry 4046 in the panel certificates modulo 181. -/
noncomputable def e181x4046 : Entry :=
  ⟨((1620,-765,-2040),(2040,-360,1755),(765,2580,-360)),0,0,170⟩
/-- Rotation entry 4047 in the panel certificates modulo 181. -/
noncomputable def e181x4047 : Entry := ⟨((-2040,765,-1620),(360,2580,765),(1755,360,-2040)),0,0,177⟩
/-- Rotation entry 4048 in the panel certificates modulo 181. -/
noncomputable def e181x4048 : Entry :=
  ⟨((-250,-2215,-1550),(775,-1550,2090),(2590,250,-775)),2,0,43⟩
/-- Rotation entry 4049 in the panel certificates modulo 181. -/
noncomputable def e181x4049 : Entry :=
  ⟨((665,110,-2630),(1930,-1865,410),(-1790,-1970,-535)),2,0,62⟩
/-- Rotation entry 4050 in the panel certificates modulo 181. -/
noncomputable def e181x4050 : Entry :=
  ⟨((1790,1610,1255),(-1145,-590,2390),(1690,-2105,290)),2,0,95⟩
/-- Rotation entry 4051 in the panel certificates modulo 181. -/
noncomputable def e181x4051 : Entry :=
  ⟨((1810,1810,905),(-710,1705,-1990),(1895,-1090,-1610)),2,0,150⟩
/-- Rotation entry 4052 in the panel certificates modulo 181. -/
noncomputable def e181x4052 : Entry :=
  ⟨((10,1570,-2215),(-2615,-590,-430),(730,-2135,-1510)),2,0,152⟩
/-- Rotation entry 4053 in the panel certificates modulo 181. -/
noncomputable def e181x4053 : Entry :=
  ⟨((-1605,360,-2160),(1512,-1755,-1416),(1584,2040,-837)),0,3,5⟩
/-- Rotation entry 4054 in the panel certificates modulo 181. -/
noncomputable def e181x4054 : Entry :=
  ⟨((744,315,-2592),(1467,-2280,144),(-2160,-1440,-795)),0,3,16⟩
/-- Rotation entry 4055 in the panel certificates modulo 181. -/
noncomputable def e181x4055 : Entry :=
  ⟨((-432,2205,-1524),(-2124,660,1557),(-1635,-1440,-1620)),0,3,40⟩
/-- Rotation entry 4056 in the panel certificates modulo 181. -/
noncomputable def e181x4056 : Entry :=
  ⟨((-180,-2160,-1635),(1323,-1500,1836),(2364,675,-1152)),0,3,46⟩
/-- Rotation entry 4057 in the panel certificates modulo 181. -/
noncomputable def e181x4057 : Entry :=
  ⟨((-1365,1260,-1980),(-1764,960,1827),(1548,2205,336)),0,3,140⟩
/-- Rotation entry 4058 in the panel certificates modulo 181. -/
noncomputable def e181x4058 : Entry := ⟨((0,0,-2715),(2715,0,0),(0,2715,0)),0,0,0⟩
/-- Rotation entry 4059 in the panel certificates modulo 181. -/
noncomputable def e181x4059 : Entry := ⟨((2172,-1629,0),(0,0,2715),(1629,2172,0)),0,1,0⟩
/-- Rotation entry 4060 in the panel certificates modulo 181. -/
noncomputable def e181x4060 : Entry := ⟨((1605,360,-2160),(2160,180,1635),(360,-2685,-180)),0,0,4⟩
/-- Rotation entry 4061 in the panel certificates modulo 181. -/
noncomputable def e181x4061 : Entry := ⟨((0,2715,0),(-285,0,2700),(-2700,0,-285)),0,0,11⟩
/-- Rotation entry 4062 in the panel certificates modulo 181. -/
noncomputable def e181x4062 : Entry :=
  ⟨((1440,1620,1635),(-2160,285,1620),(-795,2160,-1440)),0,0,22⟩
/-- Rotation entry 4063 in the panel certificates modulo 181. -/
noncomputable def e181x4063 : Entry :=
  ⟨((2160,1620,-285),(-1440,1635,-1620),(-795,1440,2160)),0,0,23⟩
/-- Rotation entry 4064 in the panel certificates modulo 181. -/
noncomputable def e181x4064 : Entry :=
  ⟨((-1620,285,-2160),(1635,-1620,-1440),(1440,2160,-795)),0,0,31⟩
/-- Rotation entry 4065 in the panel certificates modulo 181. -/
noncomputable def e181x4065 : Entry := ⟨((180,2685,360),(-1635,-180,2160),(-2160,360,-1605)),0,0,37⟩
/-- Rotation entry 4066 in the panel certificates modulo 181. -/
noncomputable def e181x4066 : Entry :=
  ⟨((1440,-2160,-795),(-1620,-285,-2160),(1635,1620,-1440)),0,0,41⟩
/-- Rotation entry 4067 in the panel certificates modulo 181. -/
noncomputable def e181x4067 : Entry :=
  ⟨((-960,2205,-1260),(-2520,-660,765),(-315,-1440,-2280)),0,0,57⟩
/-- Rotation entry 4068 in the panel certificates modulo 181. -/
noncomputable def e181x4068 : Entry := ⟨((2520,765,660),(960,-1260,-2205),(-315,2280,-1440)),0,0,61⟩
/-- Rotation entry 4069 in the panel certificates modulo 181. -/
noncomputable def e181x4069 : Entry := ⟨((765,2520,660),(1260,-960,2205),(-2280,315,1440)),0,0,70⟩
/-- Rotation entry 4070 in the panel certificates modulo 181. -/
noncomputable def e181x4070 : Entry := ⟨((765,2280,1260),(-2520,315,960),(-660,1440,-2205)),0,0,87⟩
/-- Rotation entry 4071 in the panel certificates modulo 181. -/
noncomputable def e181x4071 : Entry :=
  ⟨((-675,2340,1200),(1500,-675,2160),(2160,1200,-1125)),0,0,107⟩
/-- Rotation entry 4072 in the panel certificates modulo 181. -/
noncomputable def e181x4072 : Entry :=
  ⟨((1200,2340,675),(1125,-1200,2160),(-2160,675,1500)),0,0,116⟩
/-- Rotation entry 4073 in the panel certificates modulo 181. -/
noncomputable def e181x4073 : Entry := ⟨((900,660,-2475),(-660,-2475,-900),(2475,-900,660)),0,0,119⟩
/-- Rotation entry 4074 in the panel certificates modulo 181. -/
noncomputable def e181x4074 : Entry :=
  ⟨((-1125,2160,-1200),(1200,-675,-2340),(2160,1500,675)),0,0,125⟩
/-- Rotation entry 4075 in the panel certificates modulo 181. -/
noncomputable def e181x4075 : Entry :=
  ⟨((555,2340,-1260),(2340,180,1365),(-1260,1365,1980)),0,0,157⟩
/-- Rotation entry 4076 in the panel certificates modulo 181. -/
noncomputable def e181x4076 : Entry := ⟨((765,2580,360),(1620,-765,2040),(-2040,360,1755)),0,0,159⟩
/-- Rotation entry 4077 in the panel certificates modulo 181. -/
noncomputable def e181x4077 : Entry :=
  ⟨((765,-2040,-1620),(-360,-1755,2040),(2580,360,765)),0,0,164⟩
/-- Rotation entry 4078 in the panel certificates modulo 181. -/
noncomputable def e181x4078 : Entry :=
  ⟨((-765,1620,-2040),(-360,2040,1755),(-2580,-765,360)),0,0,165⟩
/-- Rotation entry 4079 in the panel certificates modulo 181. -/
noncomputable def e181x4079 : Entry :=
  ⟨((2040,360,-1755),(-1620,-765,-2040),(-765,2580,-360)),0,0,167⟩
/-- Rotation entry 4080 in the panel certificates modulo 181. -/
noncomputable def e181x4080 : Entry :=
  ⟨((2040,-1620,-765),(360,-765,2580),(-1755,-2040,-360)),0,0,176⟩
/-- Rotation entry 4081 in the panel certificates modulo 181. -/
noncomputable def e181x4081 : Entry :=
  ⟨((1390,-1790,-1495),(-2210,-455,-1510),(745,1990,-1690)),2,0,28⟩
/-- Rotation entry 4082 in the panel certificates modulo 181. -/
noncomputable def e181x4082 : Entry := ⟨((-535,2630,-410),(-1970,-110,1865),(1790,665,1930)),2,0,46⟩
/-- Rotation entry 4083 in the panel certificates modulo 181. -/
noncomputable def e181x4083 : Entry :=
  ⟨((2410,730,-1015),(535,1390,2270),(-1130,2215,-1090)),2,0,113⟩
/-- Rotation entry 4084 in the panel certificates modulo 181. -/
noncomputable def e181x4084 : Entry :=
  ⟨((1390,-2270,-535),(2215,1090,1130),(730,1015,-2410)),2,0,132⟩
/-- Rotation entry 4085 in the panel certificates modulo 181. -/
noncomputable def e181x4085 : Entry := ⟨((985,-770,-2410),(2530,310,935),(-10,2585,-830)),2,0,140⟩
/-- Rotation entry 4086 in the panel certificates modulo 181. -/
noncomputable def e181x4086 : Entry := ⟨((2410,-770,-985),(935,-310,2530),(830,2585,10)),2,0,153⟩
/-- Rotation entry 4087 in the panel certificates modulo 181. -/
noncomputable def e181x4087 : Entry := ⟨((2350,535,1250),(-590,2650,-25),(1225,250,-2410)),2,0,161⟩
/-- Rotation entry 4088 in the panel certificates modulo 181. -/
noncomputable def e181x4088 : Entry := ⟨((0,2172,-1629),(0,-1629,-2172),(-2715,0,0)),0,5,0⟩
/-- Rotation entry 4089 in the panel certificates modulo 181. -/
noncomputable def e181x4089 : Entry := ⟨((905,1810,1810),(362,1810,-1991),(2534,-905,-362)),4,3,0⟩
/-- Rotation entry 4090 in the panel certificates modulo 181. -/
noncomputable def e181x4090 : Entry :=
  ⟨((360,-180,-2685),(-2160,-1635,-180),(-1605,2160,-360)),0,0,7⟩
/-- Rotation entry 4091 in the panel certificates modulo 181. -/
noncomputable def e181x4091 : Entry :=
  ⟨((1620,2160,-285),(-1440,795,-2160),(1635,-1440,-1620)),0,0,33⟩
/-- Rotation entry 4092 in the panel certificates modulo 181. -/
noncomputable def e181x4092 : Entry :=
  ⟨((-180,2685,360),(-2160,-360,1605),(-1635,180,-2160)),0,0,36⟩
/-- Rotation entry 4093 in the panel certificates modulo 181. -/
noncomputable def e181x4093 : Entry := ⟨((-315,2280,1440),(960,-1260,2205),(2520,765,-660)),0,0,95⟩
/-- Rotation entry 4094 in the panel certificates modulo 181. -/
noncomputable def e181x4094 : Entry :=
  ⟨((675,2340,1200),(-1500,-675,2160),(2160,-1200,1125)),0,0,114⟩
/-- Rotation entry 4095 in the panel certificates modulo 181. -/
noncomputable def e181x4095 : Entry :=
  ⟨((1200,675,2340),(-2160,1500,675),(1125,2160,-1200)),0,0,124⟩
/-- Rotation entry 4096 in the panel certificates modulo 181. -/
noncomputable def e181x4096 : Entry :=
  ⟨((1125,-1200,-2160),(-1200,-2340,675),(-2160,675,-1500)),0,0,126⟩
/-- Rotation entry 4097 in the panel certificates modulo 181. -/
noncomputable def e181x4097 : Entry :=
  ⟨((2340,1365,180),(1260,-1980,-1365),(-555,1260,-2340)),0,0,137⟩
/-- Rotation entry 4098 in the panel certificates modulo 181. -/
noncomputable def e181x4098 : Entry :=
  ⟨((360,1755,-2040),(765,-2040,-1620),(-2580,-360,-765)),0,0,164⟩
/-- Rotation entry 4099 in the panel certificates modulo 181. -/
noncomputable def e181x4099 : Entry :=
  ⟨((290,-1255,-2390),(-1690,1790,-1145),(2105,1610,-590)),2,0,38⟩
/-- Rotation entry 4100 in the panel certificates modulo 181. -/
noncomputable def e181x4100 : Entry := ⟨((1250,2375,-410),(2215,-950,1250),(-950,910,2375)),2,0,75⟩
/-- Rotation entry 4101 in the panel certificates modulo 181. -/
noncomputable def e181x4101 : Entry :=
  ⟨((2390,1145,-590),(290,-1690,-2105),(1255,-1790,1610)),2,0,86⟩
/-- Rotation entry 4102 in the panel certificates modulo 181. -/
noncomputable def e181x4102 : Entry :=
  ⟨((2390,-1270,-215),(-830,-1865,1790),(985,1510,2030)),2,0,122⟩
/-- Rotation entry 4103 in the panel certificates modulo 181. -/
noncomputable def e181x4103 : Entry :=
  ⟨((1015,2410,-730),(2270,-535,1390),(-1090,1130,2215)),2,0,123⟩
/-- Rotation entry 4104 in the panel certificates modulo 181. -/
noncomputable def e181x4104 : Entry :=
  ⟨((1895,1610,1090),(-1810,905,1810),(710,-1990,1705)),2,0,145⟩
/-- Rotation entry 4105 in the panel certificates modulo 181. -/
noncomputable def e181x4105 : Entry := ⟨((747,2580,-396),(-2604,765,72),(-180,-360,-2685)),0,3,30⟩
/-- Rotation entry 4106 in the panel certificates modulo 181. -/
noncomputable def e181x4106 : Entry :=
  ⟨((1152,1635,-1836),(675,-2160,-1500),(-2364,180,-1323)),0,3,109⟩
/-- Rotation entry 4107 in the panel certificates modulo 181. -/
noncomputable def e181x4107 : Entry :=
  ⟨((-12,2205,-1584),(-2475,-660,-900),(-1116,1440,2013)),0,3,120⟩
/-- Rotation entry 4108 in the panel certificates modulo 181. -/
noncomputable def e181x4108 : Entry :=
  ⟨((2475,-660,-900),(-1068,-765,-2376),(324,2520,-957)),0,3,121⟩
/-- Rotation entry 4109 in the panel certificates modulo 181. -/
noncomputable def e181x4109 : Entry := ⟨((1810,1810,905),(-1810,1991,-362),(905,362,-2534)),2,5,0⟩
/-- Rotation entry 4110 in the panel certificates modulo 181. -/
noncomputable def e181x4110 : Entry := ⟨((1810,1991,-362),(-1810,1810,905),(-905,362,-2534)),3,5,0⟩
/-- Rotation entry 4111 in the panel certificates modulo 181. -/
noncomputable def e181x4111 : Entry := ⟨((1810,905,-1810),(-1810,-362,-1991),(-905,2534,362)),4,5,0⟩
/-- Rotation entry 4112 in the panel certificates modulo 181. -/
noncomputable def e181x4112 : Entry := ⟨((-2715,0,0),(0,-2715,0),(0,0,2715)),0,0,0⟩
/-- Rotation entry 4113 in the panel certificates modulo 181. -/
noncomputable def e181x4113 : Entry :=
  ⟨((905,-1810,-1810),(1810,1810,-905),(-1810,905,-1810)),1,0,0⟩
/-- Rotation entry 4114 in the panel certificates modulo 181. -/
noncomputable def e181x4114 : Entry :=
  ⟨((-1810,905,1810),(905,-1810,1810),(-1810,-1810,-905)),2,0,0⟩
/-- Rotation entry 4115 in the panel certificates modulo 181. -/
noncomputable def e181x4115 : Entry :=
  ⟨((-1810,1810,-905),(-1810,-905,1810),(-905,-1810,-1810)),4,0,0⟩
/-- Rotation entry 4116 in the panel certificates modulo 181. -/
noncomputable def e181x4116 : Entry := ⟨((-2172,0,1629),(0,2715,0),(-1629,0,-2172)),0,2,0⟩
/-- Rotation entry 4117 in the panel certificates modulo 181. -/
noncomputable def e181x4117 : Entry := ⟨((-1629,2172,0),(0,0,-2715),(-2172,-1629,0)),0,4,0⟩
/-- Rotation entry 4118 in the panel certificates modulo 181. -/
noncomputable def e181x4118 : Entry := ⟨((-2715,0,0),(0,1629,-2172),(0,2172,1629)),0,6,0⟩
/-- Rotation entry 4119 in the panel certificates modulo 181. -/
noncomputable def e181x4119 : Entry :=
  ⟨((-362,905,-2534),(1810,-1810,-905),(-1991,-1810,-362)),3,3,0⟩
/-- Rotation entry 4120 in the panel certificates modulo 181. -/
noncomputable def e181x4120 : Entry :=
  ⟨((-1605,-2160,-360),(360,180,-2685),(-2160,1635,-180)),0,0,1⟩
/-- Rotation entry 4121 in the panel certificates modulo 181. -/
noncomputable def e181x4121 : Entry :=
  ⟨((-360,-180,-2685),(-2160,1635,180),(-1605,-2160,360)),0,0,2⟩
/-- Rotation entry 4122 in the panel certificates modulo 181. -/
noncomputable def e181x4122 : Entry := ⟨((-360,-2685,-180),(1605,-360,2160),(-2160,180,1635)),0,0,5⟩
/-- Rotation entry 4123 in the panel certificates modulo 181. -/
noncomputable def e181x4123 : Entry := ⟨((-1605,360,2160),(-360,-2685,180),(-2160,180,-1635)),0,0,6⟩
/-- Rotation entry 4124 in the panel certificates modulo 181. -/
noncomputable def e181x4124 : Entry :=
  ⟨((-2160,-1635,-180),(360,-180,-2685),(1605,-2160,360)),0,0,7⟩
/-- Rotation entry 4125 in the panel certificates modulo 181. -/
noncomputable def e181x4125 : Entry := ⟨((-2160,-1635,180),(-1605,2160,360),(360,-180,2685)),0,0,8⟩
/-- Rotation entry 4126 in the panel certificates modulo 181. -/
noncomputable def e181x4126 : Entry := ⟨((-2700,0,-285),(0,2715,0),(285,0,-2700)),0,0,11⟩
/-- Rotation entry 4127 in the panel certificates modulo 181. -/
noncomputable def e181x4127 : Entry :=
  ⟨((285,-2160,-1620),(-1620,-1440,1635),(-2160,795,-1440)),0,0,13⟩
/-- Rotation entry 4128 in the panel certificates modulo 181. -/
noncomputable def e181x4128 : Entry :=
  ⟨((-2160,795,1440),(-285,2160,-1620),(-1620,-1440,-1635)),0,0,14⟩
/-- Rotation entry 4129 in the panel certificates modulo 181. -/
noncomputable def e181x4129 : Entry :=
  ⟨((-2160,-1440,795),(1620,-1635,1440),(-285,1620,2160)),0,0,15⟩
/-- Rotation entry 4130 in the panel certificates modulo 181. -/
noncomputable def e181x4130 : Entry :=
  ⟨((-285,-2160,1620),(-1620,1440,1635),(-2160,-795,-1440)),0,0,19⟩
/-- Rotation entry 4131 in the panel certificates modulo 181. -/
noncomputable def e181x4131 : Entry :=
  ⟨((-285,-2160,-1620),(2160,795,-1440),(1620,-1440,1635)),0,0,20⟩
/-- Rotation entry 4132 in the panel certificates modulo 181. -/
noncomputable def e181x4132 : Entry :=
  ⟨((795,-2160,-1440),(2160,-285,1620),(-1440,-1620,1635)),0,0,21⟩
/-- Rotation entry 4133 in the panel certificates modulo 181. -/
noncomputable def e181x4133 : Entry := ⟨((-2160,285,1620),(1440,1620,1635),(795,-2160,1440)),0,0,22⟩
/-- Rotation entry 4134 in the panel certificates modulo 181. -/
noncomputable def e181x4134 : Entry :=
  ⟨((-1440,1635,-1620),(2160,1620,-285),(795,-1440,-2160)),0,0,23⟩
/-- Rotation entry 4135 in the panel certificates modulo 181. -/
noncomputable def e181x4135 : Entry :=
  ⟨((-1440,1635,1620),(-795,1440,-2160),(-2160,-1620,-285)),0,0,24⟩
/-- Rotation entry 4136 in the panel certificates modulo 181. -/
noncomputable def e181x4136 : Entry :=
  ⟨((-795,-1440,2160),(2160,-1620,-285),(-1440,-1635,-1620)),0,0,25⟩
/-- Rotation entry 4137 in the panel certificates modulo 181. -/
noncomputable def e181x4137 : Entry :=
  ⟨((-2160,-285,-1620),(1440,-1620,-1635),(-795,-2160,1440)),0,0,27⟩
/-- Rotation entry 4138 in the panel certificates modulo 181. -/
noncomputable def e181x4138 : Entry :=
  ⟨((-2160,-285,1620),(795,2160,1440),(-1440,1620,-1635)),0,0,28⟩
/-- Rotation entry 4139 in the panel certificates modulo 181. -/
noncomputable def e181x4139 : Entry :=
  ⟨((-1440,795,-2160),(1620,2160,-285),(-1635,1440,1620)),0,0,33⟩
/-- Rotation entry 4140 in the panel certificates modulo 181. -/
noncomputable def e181x4140 : Entry :=
  ⟨((180,-2685,360),(1635,-180,-2160),(-2160,-360,-1605)),0,0,35⟩
/-- Rotation entry 4141 in the panel certificates modulo 181. -/
noncomputable def e181x4141 : Entry := ⟨((-2160,-360,1605),(-180,2685,360),(1635,-180,2160)),0,0,36⟩
/-- Rotation entry 4142 in the panel certificates modulo 181. -/
noncomputable def e181x4142 : Entry := ⟨((-2160,360,-1605),(-1635,-180,2160),(180,2685,360)),0,0,37⟩
/-- Rotation entry 4143 in the panel certificates modulo 181. -/
noncomputable def e181x4143 : Entry := ⟨((-2160,360,1605),(1635,180,2160),(180,2685,-360)),0,0,38⟩
/-- Rotation entry 4144 in the panel certificates modulo 181. -/
noncomputable def e181x4144 : Entry :=
  ⟨((-1635,-1440,1620),(1440,795,2160),(1620,-2160,-285)),0,0,39⟩
/-- Rotation entry 4145 in the panel certificates modulo 181. -/
noncomputable def e181x4145 : Entry :=
  ⟨((-1440,-795,2160),(1635,1440,1620),(-1620,2160,-285)),0,0,40⟩
/-- Rotation entry 4146 in the panel certificates modulo 181. -/
noncomputable def e181x4146 : Entry :=
  ⟨((-1635,-1620,1440),(1440,-2160,-795),(-1620,-285,-2160)),0,0,41⟩
/-- Rotation entry 4147 in the panel certificates modulo 181. -/
noncomputable def e181x4147 : Entry :=
  ⟨((-1635,-2160,180),(2160,-1605,360),(180,-360,-2685)),0,0,43⟩
/-- Rotation entry 4148 in the panel certificates modulo 181. -/
noncomputable def e181x4148 : Entry :=
  ⟨((-360,-1605,-2160),(180,2160,-1635),(-2685,360,180)),0,0,45⟩
/-- Rotation entry 4149 in the panel certificates modulo 181. -/
noncomputable def e181x4149 : Entry := ⟨((-2685,360,-180),(180,2160,1635),(360,1605,-2160)),0,0,46⟩
/-- Rotation entry 4150 in the panel certificates modulo 181. -/
noncomputable def e181x4150 : Entry :=
  ⟨((-2685,180,-360),(360,2160,-1605),(180,-1635,-2160)),0,0,48⟩
/-- Rotation entry 4151 in the panel certificates modulo 181. -/
noncomputable def e181x4151 : Entry :=
  ⟨((-180,-1635,-2160),(360,-2160,1605),(-2685,-180,360)),0,0,49⟩
/-- Rotation entry 4152 in the panel certificates modulo 181. -/
noncomputable def e181x4152 : Entry :=
  ⟨((180,1635,-2160),(360,-2160,-1605),(-2685,-180,-360)),0,0,50⟩
/-- Rotation entry 4153 in the panel certificates modulo 181. -/
noncomputable def e181x4153 : Entry :=
  ⟨((-2685,-360,180),(-360,1605,-2160),(180,-2160,-1635)),0,0,51⟩
/-- Rotation entry 4154 in the panel certificates modulo 181. -/
noncomputable def e181x4154 : Entry :=
  ⟨((-2685,-360,-180),(-360,1605,2160),(-180,2160,-1635)),0,0,52⟩
/-- Rotation entry 4155 in the panel certificates modulo 181. -/
noncomputable def e181x4155 : Entry := ⟨((-2715,0,0),(0,-285,-2700),(0,2700,-285)),0,0,53⟩
/-- Rotation entry 4156 in the panel certificates modulo 181. -/
noncomputable def e181x4156 : Entry := ⟨((-2280,765,-1260),(315,2520,960),(-1440,-660,2205)),0,0,55⟩
/-- Rotation entry 4157 in the panel certificates modulo 181. -/
noncomputable def e181x4157 : Entry :=
  ⟨((-2520,765,660),(315,2280,-1440),(-960,-1260,-2205)),0,0,56⟩
/-- Rotation entry 4158 in the panel certificates modulo 181. -/
noncomputable def e181x4158 : Entry := ⟨((-2520,-660,765),(-960,2205,-1260),(315,1440,2280)),0,0,57⟩
/-- Rotation entry 4159 in the panel certificates modulo 181. -/
noncomputable def e181x4159 : Entry :=
  ⟨((-2520,-765,-660),(315,-2280,1440),(960,-1260,-2205)),0,0,61⟩
/-- Rotation entry 4160 in the panel certificates modulo 181. -/
noncomputable def e181x4160 : Entry :=
  ⟨((-2280,-765,1260),(1440,-660,2205),(315,-2520,-960)),0,0,62⟩
/-- Rotation entry 4161 in the panel certificates modulo 181. -/
noncomputable def e181x4161 : Entry := ⟨((-2520,-315,960),(-765,2280,-1260),(660,1440,2205)),0,0,64⟩
/-- Rotation entry 4162 in the panel certificates modulo 181. -/
noncomputable def e181x4162 : Entry :=
  ⟨((-2520,-960,-315),(660,-2205,1440),(765,-1260,-2280)),0,0,65⟩
/-- Rotation entry 4163 in the panel certificates modulo 181. -/
noncomputable def e181x4163 : Entry :=
  ⟨((-1260,2205,960),(-765,660,-2520),(-2280,-1440,315)),0,0,66⟩
/-- Rotation entry 4164 in the panel certificates modulo 181. -/
noncomputable def e181x4164 : Entry := ⟨((-2280,1440,-315),(1260,2205,960),(-765,-660,2520)),0,0,67⟩
/-- Rotation entry 4165 in the panel certificates modulo 181. -/
noncomputable def e181x4165 : Entry :=
  ⟨((-1260,960,-2205),(2280,-315,-1440),(-765,-2520,-660)),0,0,70⟩
/-- Rotation entry 4166 in the panel certificates modulo 181. -/
noncomputable def e181x4166 : Entry :=
  ⟨((-660,-2520,-765),(-1440,-315,2280),(-2205,960,-1260)),0,0,72⟩
/-- Rotation entry 4167 in the panel certificates modulo 181. -/
noncomputable def e181x4167 : Entry :=
  ⟨((-2205,660,-1440),(-1260,765,2280),(-960,-2520,315)),0,0,74⟩
/-- Rotation entry 4168 in the panel certificates modulo 181. -/
noncomputable def e181x4168 : Entry :=
  ⟨((-2205,-660,1440),(-960,2520,-315),(-1260,-765,-2280)),0,0,75⟩
/-- Rotation entry 4169 in the panel certificates modulo 181. -/
noncomputable def e181x4169 : Entry :=
  ⟨((-2205,-1260,-960),(-1440,2280,315),(660,765,-2520)),0,0,76⟩
/-- Rotation entry 4170 in the panel certificates modulo 181. -/
noncomputable def e181x4170 : Entry :=
  ⟨((-2205,-960,1260),(-660,2520,765),(-1440,315,-2280)),0,0,77⟩
/-- Rotation entry 4171 in the panel certificates modulo 181. -/
noncomputable def e181x4171 : Entry :=
  ⟨((-2205,-1440,-660),(-1260,2280,-765),(960,-315,-2520)),0,0,78⟩
/-- Rotation entry 4172 in the panel certificates modulo 181. -/
noncomputable def e181x4172 : Entry :=
  ⟨((660,-2520,765),(1440,-315,-2280),(-2205,-960,-1260)),0,0,79⟩
/-- Rotation entry 4173 in the panel certificates modulo 181. -/
noncomputable def e181x4173 : Entry :=
  ⟨((-2205,-1440,660),(1260,-2280,-765),(-960,315,-2520)),0,0,80⟩
/-- Rotation entry 4174 in the panel certificates modulo 181. -/
noncomputable def e181x4174 : Entry :=
  ⟨((-1440,2280,-315),(2205,1260,-960),(-660,-765,-2520)),0,0,82⟩
/-- Rotation entry 4175 in the panel certificates modulo 181. -/
noncomputable def e181x4175 : Entry :=
  ⟨((-1440,-2280,315),(2205,-1260,960),(660,-765,-2520)),0,0,83⟩
/-- Rotation entry 4176 in the panel certificates modulo 181. -/
noncomputable def e181x4176 : Entry :=
  ⟨((-2205,1440,-660),(960,315,-2520),(-1260,-2280,-765)),0,0,85⟩
/-- Rotation entry 4177 in the panel certificates modulo 181. -/
noncomputable def e181x4177 : Entry := ⟨((-2205,960,1260),(1440,315,2280),(-660,-2520,765)),0,0,86⟩
/-- Rotation entry 4178 in the panel certificates modulo 181. -/
noncomputable def e181x4178 : Entry := ⟨((-2520,315,960),(765,2280,1260),(660,-1440,2205)),0,0,87⟩
/-- Rotation entry 4179 in the panel certificates modulo 181. -/
noncomputable def e181x4179 : Entry :=
  ⟨((-2280,315,-1440),(1260,-960,-2205),(765,2520,-660)),0,0,88⟩
/-- Rotation entry 4180 in the panel certificates modulo 181. -/
noncomputable def e181x4180 : Entry := ⟨((-1260,-2205,960),(765,660,2520),(2280,-1440,-315)),0,0,89⟩
/-- Rotation entry 4181 in the panel certificates modulo 181. -/
noncomputable def e181x4181 : Entry :=
  ⟨((-765,-1260,2280),(2520,-960,315),(-660,-2205,-1440)),0,0,90⟩
/-- Rotation entry 4182 in the panel certificates modulo 181. -/
noncomputable def e181x4182 : Entry :=
  ⟨((-765,660,2520),(1260,-2205,960),(-2280,-1440,-315)),0,0,92⟩
/-- Rotation entry 4183 in the panel certificates modulo 181. -/
noncomputable def e181x4183 : Entry :=
  ⟨((-2520,-315,-960),(-660,-1440,2205),(-765,2280,1260)),0,0,94⟩
/-- Rotation entry 4184 in the panel certificates modulo 181. -/
noncomputable def e181x4184 : Entry :=
  ⟨((-960,1260,-2205),(-315,2280,1440),(-2520,-765,660)),0,0,95⟩
/-- Rotation entry 4185 in the panel certificates modulo 181. -/
noncomputable def e181x4185 : Entry :=
  ⟨((-2280,-765,-1260),(1440,-660,-2205),(-315,2520,-960)),0,0,96⟩
/-- Rotation entry 4186 in the panel certificates modulo 181. -/
noncomputable def e181x4186 : Entry :=
  ⟨((315,-960,-2520),(1440,2205,-660),(-2280,1260,-765)),0,0,97⟩
/-- Rotation entry 4187 in the panel certificates modulo 181. -/
noncomputable def e181x4187 : Entry :=
  ⟨((-1440,2205,-660),(315,960,2520),(-2280,-1260,765)),0,0,100⟩
/-- Rotation entry 4188 in the panel certificates modulo 181. -/
noncomputable def e181x4188 : Entry :=
  ⟨((-1440,-660,-2205),(-315,-2520,960),(-2280,765,1260)),0,0,101⟩
/-- Rotation entry 4189 in the panel certificates modulo 181. -/
noncomputable def e181x4189 : Entry := ⟨((-2520,765,-660),(960,1260,-2205),(315,2280,1440)),0,0,102⟩
/-- Rotation entry 4190 in the panel certificates modulo 181. -/
noncomputable def e181x4190 : Entry :=
  ⟨((-2475,-900,-660),(-900,660,2475),(-660,2475,-900)),0,0,103⟩
/-- Rotation entry 4191 in the panel certificates modulo 181. -/
noncomputable def e181x4191 : Entry := ⟨((-2475,660,-900),(900,2475,-660),(-660,900,2475)),0,0,105⟩
/-- Rotation entry 4192 in the panel certificates modulo 181. -/
noncomputable def e181x4192 : Entry :=
  ⟨((-900,-660,-2475),(2475,-900,-660),(-660,-2475,900)),0,0,106⟩
/-- Rotation entry 4193 in the panel certificates modulo 181. -/
noncomputable def e181x4193 : Entry :=
  ⟨((-675,1500,-2160),(2340,-675,-1200),(-1200,-2160,-1125)),0,0,108⟩
/-- Rotation entry 4194 in the panel certificates modulo 181. -/
noncomputable def e181x4194 : Entry :=
  ⟨((-2340,-1200,675),(1200,-1125,2160),(675,-2160,-1500)),0,0,109⟩
/-- Rotation entry 4195 in the panel certificates modulo 181. -/
noncomputable def e181x4195 : Entry :=
  ⟨((-1500,-2160,-675),(675,-1200,2340),(2160,-1125,-1200)),0,0,110⟩
/-- Rotation entry 4196 in the panel certificates modulo 181. -/
noncomputable def e181x4196 : Entry :=
  ⟨((-675,-1200,2340),(1500,-2160,-675),(-2160,-1125,-1200)),0,0,111⟩
/-- Rotation entry 4197 in the panel certificates modulo 181. -/
noncomputable def e181x4197 : Entry :=
  ⟨((-2340,1200,-675),(675,2160,1500),(-1200,-1125,2160)),0,0,112⟩
/-- Rotation entry 4198 in the panel certificates modulo 181. -/
noncomputable def e181x4198 : Entry :=
  ⟨((-1500,-675,2160),(675,2340,1200),(-2160,1200,-1125)),0,0,114⟩
/-- Rotation entry 4199 in the panel certificates modulo 181. -/
noncomputable def e181x4199 : Entry :=
  ⟨((-1200,-2340,-675),(1125,-1200,2160),(-2160,675,1500)),0,0,116⟩
/-- Rotation entry 4200 in the panel certificates modulo 181. -/
noncomputable def e181x4200 : Entry :=
  ⟨((-1125,-1200,2160),(2160,675,1500),(-1200,2340,675)),0,0,117⟩
/-- Rotation entry 4201 in the panel certificates modulo 181. -/
noncomputable def e181x4201 : Entry :=
  ⟨((-1125,-2160,-1200),(1200,675,-2340),(-2160,1500,-675)),0,0,118⟩
/-- Rotation entry 4202 in the panel certificates modulo 181. -/
noncomputable def e181x4202 : Entry :=
  ⟨((-660,-2475,-900),(900,660,-2475),(-2475,900,-660)),0,0,119⟩
/-- Rotation entry 4203 in the panel certificates modulo 181. -/
noncomputable def e181x4203 : Entry :=
  ⟨((-2475,-660,-900),(900,-2475,-660),(660,900,-2475)),0,0,120⟩
/-- Rotation entry 4204 in the panel certificates modulo 181. -/
noncomputable def e181x4204 : Entry := ⟨((-900,-2475,-660),(660,-900,2475),(-2475,660,900)),0,0,121⟩
/-- Rotation entry 4205 in the panel certificates modulo 181. -/
noncomputable def e181x4205 : Entry :=
  ⟨((-1200,2340,-675),(2160,675,-1500),(-1125,-1200,-2160)),0,0,123⟩
/-- Rotation entry 4206 in the panel certificates modulo 181. -/
noncomputable def e181x4206 : Entry :=
  ⟨((-1125,-2160,1200),(2160,-1500,-675),(1200,675,2340)),0,0,124⟩
/-- Rotation entry 4207 in the panel certificates modulo 181. -/
noncomputable def e181x4207 : Entry :=
  ⟨((-2160,675,-1500),(1125,-1200,-2160),(1200,2340,-675)),0,0,126⟩
/-- Rotation entry 4208 in the panel certificates modulo 181. -/
noncomputable def e181x4208 : Entry :=
  ⟨((-675,-1500,-2160),(2340,675,-1200),(1200,-2160,1125)),0,0,127⟩
/-- Rotation entry 4209 in the panel certificates modulo 181. -/
noncomputable def e181x4209 : Entry :=
  ⟨((-1500,-675,-2160),(2160,-1200,-1125),(675,2340,-1200)),0,0,128⟩
/-- Rotation entry 4210 in the panel certificates modulo 181. -/
noncomputable def e181x4210 : Entry :=
  ⟨((-2160,-1125,1200),(1500,-2160,675),(675,1200,2340)),0,0,129⟩
/-- Rotation entry 4211 in the panel certificates modulo 181. -/
noncomputable def e181x4211 : Entry :=
  ⟨((-2340,-1200,-675),(-675,2160,-1500),(-1200,1125,2160)),0,0,131⟩
/-- Rotation entry 4212 in the panel certificates modulo 181. -/
noncomputable def e181x4212 : Entry :=
  ⟨((-2160,1125,-1200),(-675,1200,2340),(-1500,-2160,675)),0,0,132⟩
/-- Rotation entry 4213 in the panel certificates modulo 181. -/
noncomputable def e181x4213 : Entry :=
  ⟨((-1500,675,2160),(-675,2340,-1200),(-2160,-1200,-1125)),0,0,133⟩
/-- Rotation entry 4214 in the panel certificates modulo 181. -/
noncomputable def e181x4214 : Entry :=
  ⟨((675,-1500,-2160),(2340,-675,1200),(-1200,-2160,1125)),0,0,134⟩
/-- Rotation entry 4215 in the panel certificates modulo 181. -/
noncomputable def e181x4215 : Entry :=
  ⟨((-1260,1365,-1980),(-555,-2340,-1260),(-2340,-180,1365)),0,0,135⟩
/-- Rotation entry 4216 in the panel certificates modulo 181. -/
noncomputable def e181x4216 : Entry :=
  ⟨((-2340,1365,180),(555,1260,-2340),(-1260,-1980,-1365)),0,0,136⟩
/-- Rotation entry 4217 in the panel certificates modulo 181. -/
noncomputable def e181x4217 : Entry :=
  ⟨((-2340,-555,1260),(1365,-1260,1980),(180,2340,1365)),0,0,140⟩
/-- Rotation entry 4218 in the panel certificates modulo 181. -/
noncomputable def e181x4218 : Entry :=
  ⟨((-1980,1365,1260),(1260,2340,-555),(-1365,180,-2340)),0,0,142⟩
/-- Rotation entry 4219 in the panel certificates modulo 181. -/
noncomputable def e181x4219 : Entry :=
  ⟨((-1980,-1365,-1260),(1365,180,-2340),(1260,-2340,555)),0,0,143⟩
/-- Rotation entry 4220 in the panel certificates modulo 181. -/
noncomputable def e181x4220 : Entry :=
  ⟨((-1365,-1980,-1260),(2340,-1260,-555),(180,1365,-2340)),0,0,144⟩
/-- Rotation entry 4221 in the panel certificates modulo 181. -/
noncomputable def e181x4221 : Entry :=
  ⟨((-1260,555,2340),(1980,-1260,1365),(-1365,-2340,-180)),0,0,146⟩
/-- Rotation entry 4222 in the panel certificates modulo 181. -/
noncomputable def e181x4222 : Entry :=
  ⟨((-1365,-1260,-1980),(-180,2340,-1365),(-2340,555,1260)),0,0,147⟩
/-- Rotation entry 4223 in the panel certificates modulo 181. -/
noncomputable def e181x4223 : Entry :=
  ⟨((-1260,555,-2340),(1365,2340,-180),(-1980,1260,1365)),0,0,148⟩
/-- Rotation entry 4224 in the panel certificates modulo 181. -/
noncomputable def e181x4224 : Entry :=
  ⟨((-1365,-1980,1260),(180,1365,2340),(-2340,1260,-555)),0,0,150⟩
/-- Rotation entry 4225 in the panel certificates modulo 181. -/
noncomputable def e181x4225 : Entry :=
  ⟨((180,-1365,-2340),(1365,-1980,1260),(-2340,-1260,555)),0,0,151⟩
/-- Rotation entry 4226 in the panel certificates modulo 181. -/
noncomputable def e181x4226 : Entry :=
  ⟨((-1365,180,2340),(-1980,1365,-1260),(-1260,-2340,-555)),0,0,152⟩
/-- Rotation entry 4227 in the panel certificates modulo 181. -/
noncomputable def e181x4227 : Entry :=
  ⟨((-180,-2340,1365),(1365,-1260,-1980),(-2340,-555,-1260)),0,0,154⟩
/-- Rotation entry 4228 in the panel certificates modulo 181. -/
noncomputable def e181x4228 : Entry :=
  ⟨((-1260,1980,-1365),(555,-1260,-2340),(-2340,-1365,180)),0,0,155⟩
/-- Rotation entry 4229 in the panel certificates modulo 181. -/
noncomputable def e181x4229 : Entry :=
  ⟨((-2340,180,1365),(555,-2340,1260),(1260,1365,1980)),0,0,156⟩
/-- Rotation entry 4230 in the panel certificates modulo 181. -/
noncomputable def e181x4230 : Entry :=
  ⟨((-2340,-180,-1365),(1260,-1365,-1980),(-555,-2340,1260)),0,0,157⟩
/-- Rotation entry 4231 in the panel certificates modulo 181. -/
noncomputable def e181x4231 : Entry :=
  ⟨((-555,-1260,-2340),(2340,-1365,180),(1260,1980,-1365)),0,0,158⟩
/-- Rotation entry 4232 in the panel certificates modulo 181. -/
noncomputable def e181x4232 : Entry :=
  ⟨((-765,-1620,2040),(360,2040,1755),(-2580,765,-360)),0,0,160⟩
/-- Rotation entry 4233 in the panel certificates modulo 181. -/
noncomputable def e181x4233 : Entry := ⟨((-2580,360,765),(360,-1755,2040),(765,2040,1620)),0,0,161⟩
/-- Rotation entry 4234 in the panel certificates modulo 181. -/
noncomputable def e181x4234 : Entry :=
  ⟨((-2040,1755,-360),(765,360,-2580),(-1620,-2040,-765)),0,0,162⟩
/-- Rotation entry 4235 in the panel certificates modulo 181. -/
noncomputable def e181x4235 : Entry :=
  ⟨((-2040,-1755,360),(1620,-2040,-765),(-765,360,-2580)),0,0,163⟩
/-- Rotation entry 4236 in the panel certificates modulo 181. -/
noncomputable def e181x4236 : Entry := ⟨((-1620,-765,2040),(2040,360,1755),(-765,2580,360)),0,0,166⟩
/-- Rotation entry 4237 in the panel certificates modulo 181. -/
noncomputable def e181x4237 : Entry :=
  ⟨((-1620,-765,-2040),(2040,360,-1755),(765,-2580,360)),0,0,167⟩
/-- Rotation entry 4238 in the panel certificates modulo 181. -/
noncomputable def e181x4238 : Entry :=
  ⟨((-1620,-2040,765),(-2040,1755,360),(-765,-360,-2580)),0,0,168⟩
/-- Rotation entry 4239 in the panel certificates modulo 181. -/
noncomputable def e181x4239 : Entry :=
  ⟨((-765,360,2580),(-1620,2040,-765),(-2040,-1755,-360)),0,0,169⟩
/-- Rotation entry 4240 in the panel certificates modulo 181. -/
noncomputable def e181x4240 : Entry :=
  ⟨((-1755,360,-2040),(2040,765,-1620),(-360,2580,765)),0,0,172⟩
/-- Rotation entry 4241 in the panel certificates modulo 181. -/
noncomputable def e181x4241 : Entry :=
  ⟨((-2040,-1620,-765),(1755,-2040,-360),(-360,-765,2580)),0,0,173⟩
/-- Rotation entry 4242 in the panel certificates modulo 181. -/
noncomputable def e181x4242 : Entry := ⟨((-2040,765,1620),(1755,360,2040),(360,2580,-765)),0,0,174⟩
/-- Rotation entry 4243 in the panel certificates modulo 181. -/
noncomputable def e181x4243 : Entry :=
  ⟨((-2040,-765,-1620),(-360,2580,-765),(-1755,360,2040)),0,0,175⟩
/-- Rotation entry 4244 in the panel certificates modulo 181. -/
noncomputable def e181x4244 : Entry := ⟨((-360,765,-2580),(1755,2040,360),(-2040,1620,765)),0,0,176⟩
/-- Rotation entry 4245 in the panel certificates modulo 181. -/
noncomputable def e181x4245 : Entry :=
  ⟨((-1755,-2040,360),(2040,-1620,765),(360,-765,-2580)),0,0,178⟩
/-- Rotation entry 4246 in the panel certificates modulo 181. -/
noncomputable def e181x4246 : Entry :=
  ⟨((-1145,1790,1690),(-590,1610,-2105),(-2390,-1255,-290)),3,0,3⟩
/-- Rotation entry 4247 in the panel certificates modulo 181. -/
noncomputable def e181x4247 : Entry :=
  ⟨((-1735,-2030,-490),(2030,-1490,-1015),(-490,1015,-2470)),3,0,4⟩
/-- Rotation entry 4248 in the panel certificates modulo 181. -/
noncomputable def e181x4248 : Entry :=
  ⟨((-1705,1090,-1810),(1990,1610,-905),(710,-1895,-1810)),3,0,9⟩
/-- Rotation entry 4249 in the panel certificates modulo 181. -/
noncomputable def e181x4249 : Entry :=
  ⟨((-1090,1810,-1705),(1895,1810,710),(-1610,905,1990)),3,0,10⟩
/-- Rotation entry 4250 in the panel certificates modulo 181. -/
noncomputable def e181x4250 : Entry := ⟨((-2615,-670,-290),(-170,-490,2665),(-710,2585,430)),3,0,18⟩
/-- Rotation entry 4251 in the panel certificates modulo 181. -/
noncomputable def e181x4251 : Entry :=
  ⟨((-1015,-2030,1490),(-490,1735,2030),(-2470,490,-1015)),3,0,29⟩
/-- Rotation entry 4252 in the panel certificates modulo 181. -/
noncomputable def e181x4252 : Entry :=
  ⟨((-2650,-215,-550),(410,1150,-2425),(425,-2450,-1090)),3,0,34⟩
/-- Rotation entry 4253 in the panel certificates modulo 181. -/
noncomputable def e181x4253 : Entry := ⟨((-490,-170,-2665),(-670,-2615,290),(-2585,710,430)),3,0,42⟩
/-- Rotation entry 4254 in the panel certificates modulo 181. -/
noncomputable def e181x4254 : Entry :=
  ⟨((290,-2390,-1255),(-1690,-1145,1790),(-2105,590,-1610)),3,0,44⟩
/-- Rotation entry 4255 in the panel certificates modulo 181. -/
noncomputable def e181x4255 : Entry :=
  ⟨((775,-2590,250),(-1550,-250,2215),(-2090,-775,-1550)),3,0,47⟩
/-- Rotation entry 4256 in the panel certificates modulo 181. -/
noncomputable def e181x4256 : Entry :=
  ⟨((905,-1610,-1990),(-1810,1090,-1705),(-1810,-1895,710)),3,0,54⟩
/-- Rotation entry 4257 in the panel certificates modulo 181. -/
noncomputable def e181x4257 : Entry :=
  ⟨((-455,-1990,-1790),(1510,-1690,1495),(-2210,-745,1390)),3,0,58⟩
/-- Rotation entry 4258 in the panel certificates modulo 181. -/
noncomputable def e181x4258 : Entry :=
  ⟨((-1790,-1255,-1610),(-1145,2390,-590),(1690,290,-2105)),3,0,60⟩
/-- Rotation entry 4259 in the panel certificates modulo 181. -/
noncomputable def e181x4259 : Entry := ⟨((-985,10,-2530),(770,-2585,-310),(-2410,-830,935)),3,0,69⟩
/-- Rotation entry 4260 in the panel certificates modulo 181. -/
noncomputable def e181x4260 : Entry :=
  ⟨((-1990,-455,1790),(-1690,1510,-1495),(-745,-2210,-1390)),3,0,71⟩
/-- Rotation entry 4261 in the panel certificates modulo 181. -/
noncomputable def e181x4261 : Entry :=
  ⟨((-2390,590,-1145),(1255,1610,-1790),(-290,2105,1690)),3,0,73⟩
/-- Rotation entry 4262 in the panel certificates modulo 181. -/
noncomputable def e181x4262 : Entry :=
  ⟨((-2215,-1130,-1090),(-730,2410,-1015),(-1390,535,2270)),3,0,107⟩
/-- Rotation entry 4263 in the panel certificates modulo 181. -/
noncomputable def e181x4263 : Entry :=
  ⟨((470,-665,-2590),(1610,2170,-265),(-2135,1490,-770)),3,0,113⟩
/-- Rotation entry 4264 in the panel certificates modulo 181. -/
noncomputable def e181x4264 : Entry :=
  ⟨((-535,250,-2650),(2350,-1225,-590),(-1250,-2410,25)),3,0,138⟩
/-- Rotation entry 4265 in the panel certificates modulo 181. -/
noncomputable def e181x4265 : Entry :=
  ⟨((10,-2215,1570),(730,-1510,-2135),(-2615,-430,-590)),3,0,139⟩
/-- Rotation entry 4266 in the panel certificates modulo 181. -/
noncomputable def e181x4266 : Entry :=
  ⟨((-2410,25,1250),(-250,2650,-535),(-1225,-590,-2350)),3,0,141⟩
/-- Rotation entry 4267 in the panel certificates modulo 181. -/
noncomputable def e181x4267 : Entry :=
  ⟨((-1330,2185,-910),(1735,1610,1330),(-1610,-70,2185)),3,0,180⟩
/-- Rotation entry 4268 in the panel certificates modulo 181. -/
noncomputable def e181x4268 : Entry :=
  ⟨((-2110,1705,110),(110,310,-2695),(-1705,-2090,-310)),3,0,181⟩
/-- Rotation entry 4269 in the panel certificates modulo 181. -/
noncomputable def e181x4269 : Entry :=
  ⟨((-2215,1390,-730),(1130,535,-2410),(-1090,-2270,-1015)),3,0,182⟩
/-- Rotation entry 4270 in the panel certificates modulo 181. -/
noncomputable def e181x4270 : Entry := ⟨((-2331,1392,0),(1392,2331,0),(0,0,2715)),0,1,12⟩
/-- Rotation entry 4271 in the panel certificates modulo 181. -/
noncomputable def e181x4271 : Entry :=
  ⟨((-2124,-1557,660),(1635,-1620,1440),(432,-1524,-2205)),0,1,32⟩
/-- Rotation entry 4272 in the panel certificates modulo 181. -/
noncomputable def e181x4272 : Entry := ⟨((-1008,-69,-2520),(2331,1008,-960),(-960,2520,315)),0,1,81⟩
/-- Rotation entry 4273 in the panel certificates modulo 181. -/
noncomputable def e181x4273 : Entry := ⟨((-2280,-315,1440),(144,2592,795),(1467,-744,2160)),0,1,93⟩
/-- Rotation entry 4274 in the panel certificates modulo 181. -/
noncomputable def e181x4274 : Entry := ⟨((285,-2700,0),(1620,171,-2172),(-2160,-228,-1629)),0,5,12⟩
/-- Rotation entry 4275 in the panel certificates modulo 181. -/
noncomputable def e181x4275 : Entry :=
  ⟨((-2160,-1605,360),(-1200,1944,1467),(-1125,1008,-2256)),0,5,30⟩
/-- Rotation entry 4276 in the panel certificates modulo 181. -/
noncomputable def e181x4276 : Entry :=
  ⟨((-180,-1899,-1932),(1635,-1620,1440),(-2160,-1068,1251)),0,5,32⟩
/-- Rotation entry 4277 in the panel certificates modulo 181. -/
noncomputable def e181x4277 : Entry := ⟨((-360,579,-2628),(-765,2520,660),(-2580,-828,171)),0,5,63⟩
/-- Rotation entry 4278 in the panel certificates modulo 181. -/
noncomputable def e181x4278 : Entry := ⟨((-2340,984,-963),(1260,765,-2280),(555,2412,1116)),0,5,81⟩
/-- Rotation entry 4279 in the panel certificates modulo 181. -/
noncomputable def e181x4279 : Entry :=
  ⟨((-765,-1068,2376),(-660,2475,900),(-2520,-324,-957)),0,5,122⟩
/-- Rotation entry 4280 in the panel certificates modulo 181. -/
noncomputable def e181x4280 : Entry :=
  ⟨((-590,-1570,-2135),(1834,1337,-1490),(-1913,1766,-770)),3,1,63⟩
/-- Rotation entry 4281 in the panel certificates modulo 181. -/
noncomputable def e181x4281 : Entry :=
  ⟨((-2254,1303,770),(1510,2030,985),(-103,1246,-2410)),3,1,122⟩
/-- Rotation entry 4282 in the panel certificates modulo 181. -/
noncomputable def e181x4282 : Entry := ⟨((-1629,0,2172),(2172,0,1629),(0,2715,0)),0,3,0⟩
/-- Rotation entry 4283 in the panel certificates modulo 181. -/
noncomputable def e181x4283 : Entry := ⟨((-362,-1991,1810),(2534,362,905),(-905,1810,1810)),1,1,0⟩
/-- Rotation entry 4284 in the panel certificates modulo 181. -/
noncomputable def e181x4284 : Entry := ⟨((362,-2534,905),(1810,905,1810),(-1991,362,1810)),3,1,0⟩
/-- Rotation entry 4285 in the panel certificates modulo 181. -/
noncomputable def e181x4285 : Entry :=
  ⟨((-905,-2534,-362),(1810,-905,1810),(1810,-362,-1991)),1,5,0⟩
/-- Rotation entry 4286 in the panel certificates modulo 181. -/
noncomputable def e181x4286 : Entry :=
  ⟨((-2160,-1440,-795),(285,-1620,2160),(-1620,1635,1440)),0,0,16⟩
/-- Rotation entry 4287 in the panel certificates modulo 181. -/
noncomputable def e181x4287 : Entry :=
  ⟨((-285,-1620,2160),(-2160,1440,795),(-1620,-1635,-1440)),0,0,17⟩
/-- Rotation entry 4288 in the panel certificates modulo 181. -/
noncomputable def e181x4288 : Entry := ⟨((-1635,-180,2160),(180,2685,360),(2160,-360,1605)),0,0,37⟩
/-- Rotation entry 4289 in the panel certificates modulo 181. -/
noncomputable def e181x4289 : Entry :=
  ⟨((-180,-2685,360),(-1635,-180,-2160),(-2160,360,1605)),0,0,38⟩
/-- Rotation entry 4290 in the panel certificates modulo 181. -/
noncomputable def e181x4290 : Entry := ⟨((-1260,-765,2280),(2205,660,1440),(-960,2520,315)),0,0,81⟩
/-- Rotation entry 4291 in the panel certificates modulo 181. -/
noncomputable def e181x4291 : Entry :=
  ⟨((-2520,-315,-960),(660,1440,-2205),(-765,2280,1260)),0,0,94⟩
/-- Rotation entry 4292 in the panel certificates modulo 181. -/
noncomputable def e181x4292 : Entry :=
  ⟨((-315,-2520,960),(-1440,-660,-2205),(-2280,765,1260)),0,0,101⟩
/-- Rotation entry 4293 in the panel certificates modulo 181. -/
noncomputable def e181x4293 : Entry :=
  ⟨((-900,2475,-660),(-660,-900,-2475),(-2475,-660,900)),0,0,104⟩
/-- Rotation entry 4294 in the panel certificates modulo 181. -/
noncomputable def e181x4294 : Entry :=
  ⟨((-1125,2160,1200),(-1200,675,-2340),(-2160,-1500,675)),0,0,115⟩
/-- Rotation entry 4295 in the panel certificates modulo 181. -/
noncomputable def e181x4295 : Entry :=
  ⟨((-2340,555,-1260),(180,-2340,-1365),(-1365,-1260,1980)),0,0,145⟩
/-- Rotation entry 4296 in the panel certificates modulo 181. -/
noncomputable def e181x4296 : Entry :=
  ⟨((-360,-1755,2040),(765,-2040,-1620),(-2580,-360,-765)),0,0,164⟩
/-- Rotation entry 4297 in the panel certificates modulo 181. -/
noncomputable def e181x4297 : Entry := ⟨((-2040,1755,360),(1620,2040,-765),(765,360,2580)),0,0,168⟩
/-- Rotation entry 4298 in the panel certificates modulo 181. -/
noncomputable def e181x4298 : Entry :=
  ⟨((-2580,360,-765),(360,-1755,-2040),(-765,-2040,1620)),0,0,180⟩
/-- Rotation entry 4299 in the panel certificates modulo 181. -/
noncomputable def e181x4299 : Entry :=
  ⟨((-665,-1790,1930),(-110,-1970,-1865),(-2630,535,-410)),1,0,3⟩
/-- Rotation entry 4300 in the panel certificates modulo 181. -/
noncomputable def e181x4300 : Entry :=
  ⟨((-1610,1990,-905),(1895,710,-1810),(-1090,-1705,-1810)),1,0,9⟩
/-- Rotation entry 4301 in the panel certificates modulo 181. -/
noncomputable def e181x4301 : Entry :=
  ⟨((-1705,-1090,-1810),(710,1895,-1810),(-1990,1610,905)),1,0,12⟩
/-- Rotation entry 4302 in the panel certificates modulo 181. -/
noncomputable def e181x4302 : Entry :=
  ⟨((-1690,1145,1790),(2105,590,1610),(-290,-2390,1255)),1,0,30⟩
/-- Rotation entry 4303 in the panel certificates modulo 181. -/
noncomputable def e181x4303 : Entry :=
  ⟨((410,-2425,-1150),(425,-1090,2450),(-2650,-550,215)),1,0,42⟩
/-- Rotation entry 4304 in the panel certificates modulo 181. -/
noncomputable def e181x4304 : Entry :=
  ⟨((-250,-2215,1550),(-775,1550,2090),(-2590,-250,-775)),1,0,44⟩
/-- Rotation entry 4305 in the panel certificates modulo 181. -/
noncomputable def e181x4305 : Entry :=
  ⟨((-1970,-1865,-110),(535,-410,-2630),(-1790,1930,-665)),1,0,47⟩
/-- Rotation entry 4306 in the panel certificates modulo 181. -/
noncomputable def e181x4306 : Entry :=
  ⟨((905,-1990,1610),(-1810,710,1895),(-1810,-1705,-1090)),1,0,54⟩
/-- Rotation entry 4307 in the panel certificates modulo 181. -/
noncomputable def e181x4307 : Entry :=
  ⟨((-1495,-1510,-1690),(-1390,2210,-745),(1790,455,-1990)),1,0,69⟩
/-- Rotation entry 4308 in the panel certificates modulo 181. -/
noncomputable def e181x4308 : Entry := ⟨((-2530,-10,-985),(935,830,-2410),(-310,2585,770)),1,0,71⟩
/-- Rotation entry 4309 in the panel certificates modulo 181. -/
noncomputable def e181x4309 : Entry :=
  ⟨((-2210,-935,1270),(-1430,2110,-935),(665,1430,2210)),1,0,73⟩
/-- Rotation entry 4310 in the panel certificates modulo 181. -/
noncomputable def e181x4310 : Entry :=
  ⟨((-1090,-2425,-550),(425,410,-2650),(2450,-1150,215)),1,0,93⟩
/-- Rotation entry 4311 in the panel certificates modulo 181. -/
noncomputable def e181x4311 : Entry := ⟨((-910,-2470,665),(2470,-665,910),(665,-910,-2470)),1,0,122⟩
/-- Rotation entry 4312 in the panel certificates modulo 181. -/
noncomputable def e181x4312 : Entry :=
  ⟨((-430,590,2615),(-1510,2135,-730),(-2215,-1570,-10)),1,0,138⟩
/-- Rotation entry 4313 in the panel certificates modulo 181. -/
noncomputable def e181x4313 : Entry := ⟨((-935,310,2530),(-830,-2585,10),(-2410,770,-985)),1,0,139⟩
/-- Rotation entry 4314 in the panel certificates modulo 181. -/
noncomputable def e181x4314 : Entry :=
  ⟨((-1015,2270,-1090),(-730,-1390,-2215),(-2410,-535,1130)),1,0,176⟩
/-- Rotation entry 4315 in the panel certificates modulo 181. -/
noncomputable def e181x4315 : Entry :=
  ⟨((-1735,-1330,1610),(1610,-2185,-70),(-1330,-910,-2185)),1,0,182⟩
/-- Rotation entry 4316 in the panel certificates modulo 181. -/
noncomputable def e181x4316 : Entry :=
  ⟨((-1015,-2270,-1090),(2410,-535,-1130),(-730,1390,-2215)),3,0,171⟩
/-- Rotation entry 4317 in the panel certificates modulo 181. -/
noncomputable def e181x4317 : Entry :=
  ⟨((-2185,910,-1330),(-70,2185,1610),(1610,1330,-1735)),3,0,176⟩
/-- Rotation entry 4318 in the panel certificates modulo 181. -/
noncomputable def e181x4318 : Entry :=
  ⟨((-2160,-180,-1635),(-1251,1932,1440),(-1068,-1899,1620)),0,1,4⟩
/-- Rotation entry 4319 in the panel certificates modulo 181. -/
noncomputable def e181x4319 : Entry := ⟨((-2700,0,285),(228,1629,2160),(-171,2172,-1620)),0,1,10⟩
/-- Rotation entry 4320 in the panel certificates modulo 181. -/
noncomputable def e181x4320 : Entry :=
  ⟨((-2160,-1605,-360),(1416,-1512,-1755),(-837,1584,-2040)),0,1,29⟩
/-- Rotation entry 4321 in the panel certificates modulo 181. -/
noncomputable def e181x4321 : Entry := ⟨((-1620,-2160,-285),(171,228,-2700),(-2172,1629,0)),0,1,34⟩
/-- Rotation entry 4322 in the panel certificates modulo 181. -/
noncomputable def e181x4322 : Entry :=
  ⟨((-2013,-1584,900),(1116,-12,2475),(1440,-2205,-660)),0,1,58⟩
/-- Rotation entry 4323 in the panel certificates modulo 181. -/
noncomputable def e181x4323 : Entry :=
  ⟨((-960,-2205,1260),(1764,-1548,-1365),(-1827,-336,-1980)),0,1,60⟩
/-- Rotation entry 4324 in the panel certificates modulo 181. -/
noncomputable def e181x4324 : Entry := ⟨((-1467,744,2160),(2280,315,1440),(-144,-2592,795)),0,1,63⟩
/-- Rotation entry 4325 in the panel certificates modulo 181. -/
noncomputable def e181x4325 : Entry := ⟨((69,-1008,-2520),(1008,-2331,960),(-2520,-960,315)),0,1,91⟩
/-- Rotation entry 4326 in the panel certificates modulo 181. -/
noncomputable def e181x4326 : Entry :=
  ⟨((-1500,675,-2160),(1323,2364,-180),(-1836,1152,1635)),0,1,107⟩
/-- Rotation entry 4327 in the panel certificates modulo 181. -/
noncomputable def e181x4327 : Entry :=
  ⟨((-1152,-1836,-1635),(675,1500,-2160),(-2364,1323,180)),0,1,113⟩
/-- Rotation entry 4328 in the panel certificates modulo 181. -/
noncomputable def e181x4328 : Entry :=
  ⟨((-1365,1980,1260),(1548,-336,2205),(-1764,-1827,960)),0,1,141⟩
/-- Rotation entry 4329 in the panel certificates modulo 181. -/
noncomputable def e181x4329 : Entry :=
  ⟨((-2040,-1620,765),(-1188,2091,1260),(-1341,612,-2280)),0,1,171⟩
/-- Rotation entry 4330 in the panel certificates modulo 181. -/
noncomputable def e181x4330 : Entry :=
  ⟨((-2523,936,-360),(360,1755,2040),(-936,-1848,1755)),0,1,181⟩
/-- Rotation entry 4331 in the panel certificates modulo 181. -/
noncomputable def e181x4331 : Entry := ⟨((-2160,-1629,228),(1620,-2172,-171),(285,0,2700)),0,5,10⟩
/-- Rotation entry 4332 in the panel certificates modulo 181. -/
noncomputable def e181x4332 : Entry :=
  ⟨((-2475,-12,-1116),(-660,2205,1440),(900,1584,-2013)),0,5,91⟩
/-- Rotation entry 4333 in the panel certificates modulo 181. -/
noncomputable def e181x4333 : Entry :=
  ⟨((-2340,-675,-1200),(-555,2628,-396),(1260,-96,-2403)),0,5,113⟩
/-- Rotation entry 4334 in the panel certificates modulo 181. -/
noncomputable def e181x4334 : Entry :=
  ⟨((-360,1605,-2160),(-180,2160,1635),(-2685,-360,180)),0,0,51⟩
/-- Rotation entry 4335 in the panel certificates modulo 181. -/
noncomputable def e181x4335 : Entry :=
  ⟨((-960,315,2520),(1260,-2280,765),(-2205,-1440,-660)),0,0,78⟩
/-- Rotation entry 4336 in the panel certificates modulo 181. -/
noncomputable def e181x4336 : Entry := ⟨((-1810,710,1895),(1810,1705,1090),(905,-1990,1610)),1,0,54⟩
/-- Rotation entry 4337 in the panel certificates modulo 181. -/
noncomputable def e181x4337 : Entry := ⟨((-1610,2170,265),(2135,1490,770),(-470,-665,2590)),1,0,134⟩
/-- Rotation entry 4338 in the panel certificates modulo 181. -/
noncomputable def e181x4338 : Entry :=
  ⟨((-1705,-1990,710),(1810,-905,1810),(-1090,1610,1895)),1,0,153⟩
/-- Rotation entry 4339 in the panel certificates modulo 181. -/
noncomputable def e181x4339 : Entry :=
  ⟨((70,2185,-1610),(-1610,1330,1735),(-2185,-910,-1330)),1,0,171⟩
/-- Rotation entry 4340 in the panel certificates modulo 181. -/
noncomputable def e181x4340 : Entry :=
  ⟨((-1225,-250,-2410),(590,-2650,-25),(2350,535,-1250)),1,0,180⟩
/-- Rotation entry 4341 in the panel certificates modulo 181. -/
noncomputable def e181x4341 : Entry :=
  ⟨((-2590,250,-775),(250,-2215,-1550),(775,1550,-2090)),3,0,30⟩
/-- Rotation entry 4342 in the panel certificates modulo 181. -/
noncomputable def e181x4342 : Entry :=
  ⟨((-1810,1090,-1705),(905,-1610,-1990),(1810,1895,-710)),3,0,54⟩
/-- Rotation entry 4343 in the panel certificates modulo 181. -/
noncomputable def e181x4343 : Entry :=
  ⟨((-1610,1790,1255),(2105,1690,290),(-590,1145,-2390)),3,0,93⟩
/-- Rotation entry 4344 in the panel certificates modulo 181. -/
noncomputable def e181x4344 : Entry :=
  ⟨((-1865,1790,-830),(1270,215,-2390),(1510,2030,985)),3,0,122⟩
/-- Rotation entry 4345 in the panel certificates modulo 181. -/
noncomputable def e181x4345 : Entry :=
  ⟨((430,-2665,-290),(-710,170,-2615),(-2585,-490,670)),3,0,134⟩
/-- Rotation entry 4346 in the panel certificates modulo 181. -/
noncomputable def e181x4346 : Entry :=
  ⟨((-2650,535,-250),(-25,-1250,-2410),(590,2350,-1225)),3,0,153⟩
/-- Rotation entry 4347 in the panel certificates modulo 181. -/
noncomputable def e181x4347 : Entry :=
  ⟨((-1512,-1416,1755),(1605,-2160,-360),(1584,837,2040)),0,1,8⟩
/-- Rotation entry 4348 in the panel certificates modulo 181. -/
noncomputable def e181x4348 : Entry :=
  ⟨((-1251,-1068,-2160),(1932,-1899,-180),(1440,1620,-1635)),0,1,21⟩
/-- Rotation entry 4349 in the panel certificates modulo 181. -/
noncomputable def e181x4349 : Entry := ⟨((-2172,1629,0),(-171,-228,2700),(1620,2160,285)),0,1,34⟩
/-- Rotation entry 4350 in the panel certificates modulo 181. -/
noncomputable def e181x4350 : Entry :=
  ⟨((-1365,1980,1260),(1764,1827,-960),(-1548,336,-2205)),0,1,141⟩
/-- Rotation entry 4351 in the panel certificates modulo 181. -/
noncomputable def e181x4351 : Entry := ⟨((-1810,-905,1810),(-1810,1810,-905),(905,1810,1810)),4,0,0⟩
/-- Rotation entry 4352 in the panel certificates modulo 181. -/
noncomputable def e181x4352 : Entry :=
  ⟨((-1440,-2160,-795),(-1635,1620,-1440),(-1620,285,2160)),0,0,32⟩
/-- Rotation entry 4353 in the panel certificates modulo 181. -/
noncomputable def e181x4353 : Entry :=
  ⟨((-315,960,-2520),(2280,-1260,-765),(-1440,-2205,-660)),0,0,59⟩
/-- Rotation entry 4354 in the panel certificates modulo 181. -/
noncomputable def e181x4354 : Entry := ⟨((-1440,2280,-315),(660,765,2520),(-2205,-1260,960)),0,0,82⟩
/-- Rotation entry 4355 in the panel certificates modulo 181. -/
noncomputable def e181x4355 : Entry := ⟨((-1440,-2205,660),(2280,-1260,765),(-315,960,2520)),0,0,97⟩
/-- Rotation entry 4356 in the panel certificates modulo 181. -/
noncomputable def e181x4356 : Entry :=
  ⟨((-2520,-660,-765),(-960,2205,1260),(-315,-1440,2280)),0,0,99⟩
/-- Rotation entry 4357 in the panel certificates modulo 181. -/
noncomputable def e181x4357 : Entry :=
  ⟨((-675,-2340,-1200),(-2160,1200,-1125),(-1500,-675,2160)),0,0,114⟩
/-- Rotation entry 4358 in the panel certificates modulo 181. -/
noncomputable def e181x4358 : Entry :=
  ⟨((-2160,-1500,-675),(-1125,2160,-1200),(1200,-675,-2340)),0,0,125⟩
/-- Rotation entry 4359 in the panel certificates modulo 181. -/
noncomputable def e181x4359 : Entry :=
  ⟨((-1365,-180,-2340),(1260,-2340,-555),(-1980,-1365,1260)),0,0,149⟩
/-- Rotation entry 4360 in the panel certificates modulo 181. -/
noncomputable def e181x4360 : Entry :=
  ⟨((1365,-1980,1260),(180,-1365,-2340),(-2340,-1260,555)),0,0,151⟩
/-- Rotation entry 4361 in the panel certificates modulo 181. -/
noncomputable def e181x4361 : Entry :=
  ⟨((-455,-1510,-2210),(1790,1495,-1390),(-1990,1690,-745)),3,0,16⟩
/-- Rotation entry 4362 in the panel certificates modulo 181. -/
noncomputable def e181x4362 : Entry := ⟨((-215,-2650,550),(1150,410,2425),(-2450,425,1090)),3,0,23⟩
/-- Rotation entry 4363 in the panel certificates modulo 181. -/
noncomputable def e181x4363 : Entry := ⟨((-775,-1550,2090),(2590,-250,775),(-250,2215,1550)),3,0,30⟩
/-- Rotation entry 4364 in the panel certificates modulo 181. -/
noncomputable def e181x4364 : Entry :=
  ⟨((-1690,-1145,1790),(290,-2390,-1255),(2105,-590,1610)),3,0,44⟩
/-- Rotation entry 4365 in the panel certificates modulo 181. -/
noncomputable def e181x4365 : Entry :=
  ⟨((-1490,-1015,-2030),(2030,490,-1735),(1015,-2470,490)),3,0,50⟩
/-- Rotation entry 4366 in the panel certificates modulo 181. -/
noncomputable def e181x4366 : Entry := ⟨((-555,-2628,396),(1260,96,2403),(2340,-675,-1200)),0,5,108⟩
/-- Rotation entry 4367 in the panel certificates modulo 181. -/
noncomputable def e181x4367 : Entry :=
  ⟨((-2160,-675,1500),(1620,-444,2133),(285,-2592,-756)),0,5,123⟩
/-- Rotation entry 4368 in the panel certificates modulo 181. -/
noncomputable def e181x4368 : Entry :=
  ⟨((-1991,1810,-362),(-362,-905,-2534),(-1810,-1810,905)),1,3,0⟩
/-- Rotation entry 4369 in the panel certificates modulo 181. -/
noncomputable def e181x4369 : Entry := ⟨((-180,-1635,2160),(2685,180,360),(360,-2160,-1605)),0,0,50⟩
/-- Rotation entry 4370 in the panel certificates modulo 181. -/
noncomputable def e181x4370 : Entry := ⟨((315,-2520,-960),(2280,765,-1260),(1440,-660,2205)),0,0,62⟩
/-- Rotation entry 4371 in the panel certificates modulo 181. -/
noncomputable def e181x4371 : Entry := ⟨((765,-2520,-660),(2280,315,1440),(-1260,-960,2205)),0,0,63⟩
/-- Rotation entry 4372 in the panel certificates modulo 181. -/
noncomputable def e181x4372 : Entry :=
  ⟨((555,-2340,1260),(-2340,180,1365),(-1260,-1365,-1980)),0,0,156⟩
/-- Rotation entry 4373 in the panel certificates modulo 181. -/
noncomputable def e181x4373 : Entry :=
  ⟨((-170,-2665,490),(2615,-290,-670),(-710,-430,-2585)),3,0,13⟩
/-- Rotation entry 4374 in the panel certificates modulo 181. -/
noncomputable def e181x4374 : Entry :=
  ⟨((-1495,-1790,-1390),(1510,455,-2210),(-1690,1990,-745)),3,0,31⟩
/-- Rotation entry 4375 in the panel certificates modulo 181. -/
noncomputable def e181x4375 : Entry := ⟨((-2615,170,-710),(290,2665,-430),(670,-490,-2585)),3,0,115⟩
/-- Rotation entry 4376 in the panel certificates modulo 181. -/
noncomputable def e181x4376 : Entry :=
  ⟨((310,-1705,-2090),(-110,-2110,1705),(-2695,-110,-310)),3,0,159⟩
/-- Rotation entry 4377 in the panel certificates modulo 181. -/
noncomputable def e181x4377 : Entry :=
  ⟨((-1250,-535,2350),(25,-2650,-590),(-2410,250,-1225)),3,0,168⟩
/-- Rotation entry 4378 in the panel certificates modulo 181. -/
noncomputable def e181x4378 : Entry :=
  ⟨((250,-1225,2410),(-535,2350,1250),(-2650,-590,-25)),3,0,174⟩
/-- Rotation entry 4379 in the panel certificates modulo 181. -/
noncomputable def e181x4379 : Entry :=
  ⟨((-2205,756,-1392),(1260,2283,-756),(960,-1260,-2205)),0,5,61⟩
/-- Rotation entry 4380 in the panel certificates modulo 181. -/
noncomputable def e181x4380 : Entry :=
  ⟨((-2040,1188,-1341),(-765,1260,2280),(-1620,-2091,612)),0,5,65⟩
/-- Rotation entry 4381 in the panel certificates modulo 181. -/
noncomputable def e181x4381 : Entry :=
  ⟨((-2340,-963,-984),(-1260,2280,765),(-555,-1116,2412)),0,5,80⟩
/-- Rotation entry 4382 in the panel certificates modulo 181. -/
noncomputable def e181x4382 : Entry :=
  ⟨((-1620,-1557,1524),(1440,660,2205),(1635,-2124,-432)),0,5,101⟩
/-- Rotation entry 4383 in the panel certificates modulo 181. -/
noncomputable def e181x4383 : Entry :=
  ⟨((-1440,-2013,1116),(660,900,2475),(2205,-1584,-12)),0,5,104⟩
/-- Rotation entry 4384 in the panel certificates modulo 181. -/
noncomputable def e181x4384 : Entry :=
  ⟨((-1635,-1620,-1440),(-1620,-285,2160),(1440,-2160,795)),0,0,42⟩
/-- Rotation entry 4385 in the panel certificates modulo 181. -/
noncomputable def e181x4385 : Entry := ⟨((0,-2700,285),(2715,0,0),(0,285,2700)),0,0,53⟩
/-- Rotation entry 4386 in the panel certificates modulo 181. -/
noncomputable def e181x4386 : Entry :=
  ⟨((-2280,-1440,-315),(765,-660,-2520),(1260,-2205,960)),0,0,92⟩
/-- Rotation entry 4387 in the panel certificates modulo 181. -/
noncomputable def e181x4387 : Entry :=
  ⟨((-660,-900,2475),(-900,2475,660),(-2475,-660,-900)),0,0,120⟩
/-- Rotation entry 4388 in the panel certificates modulo 181. -/
noncomputable def e181x4388 : Entry :=
  ⟨((-1365,1260,-1980),(-2340,-555,1260),(-180,-2340,-1365)),0,0,140⟩
/-- Rotation entry 4389 in the panel certificates modulo 181. -/
noncomputable def e181x4389 : Entry :=
  ⟨((-935,-2110,-1430),(-1270,-935,2210),(2210,-1430,665)),3,0,61⟩
/-- Rotation entry 4390 in the panel certificates modulo 181. -/
noncomputable def e181x4390 : Entry :=
  ⟨((-2590,-470,665),(770,-2135,1490),(-265,-1610,-2170)),3,0,117⟩
/-- Rotation entry 4391 in the panel certificates modulo 181. -/
noncomputable def e181x4391 : Entry :=
  ⟨((1270,215,-2390),(-1865,1790,-830),(-1510,-2030,-985)),3,0,122⟩
/-- Rotation entry 4392 in the panel certificates modulo 181. -/
noncomputable def e181x4392 : Entry :=
  ⟨((-1090,-1610,1895),(1810,905,1810),(-1705,1990,710)),3,0,146⟩
/-- Rotation entry 4393 in the panel certificates modulo 181. -/
noncomputable def e181x4393 : Entry :=
  ⟨((837,-1584,-2040),(2160,1605,-360),(-1416,1512,-1755)),0,1,30⟩
/-- Rotation entry 4394 in the panel certificates modulo 181. -/
noncomputable def e181x4394 : Entry :=
  ⟨((-2280,-315,1440),(-1467,744,-2160),(-144,-2592,-795)),0,1,93⟩
/-- Rotation entry 4395 in the panel certificates modulo 181. -/
noncomputable def e181x4395 : Entry := ⟨((216,-987,-2520),(315,2520,-960),(-2688,216,-315)),0,1,101⟩
/-- Rotation entry 4396 in the panel certificates modulo 181. -/
noncomputable def e181x4396 : Entry :=
  ⟨((-2580,360,-765),(-828,-579,2520),(-171,-2628,-660)),0,1,180⟩
/-- Rotation entry 4397 in the panel certificates modulo 181. -/
noncomputable def e181x4397 : Entry :=
  ⟨((-2018,1526,985),(250,-1225,2410),(-1799,-1882,-770)),3,1,174⟩
/-- Rotation entry 4398 in the panel certificates modulo 181. -/
noncomputable def e181x4398 : Entry := ⟨((362,-2534,905),(1810,905,1810),(1991,-362,-1810)),3,1,0⟩
/-- Rotation entry 4399 in the panel certificates modulo 181. -/
noncomputable def e181x4399 : Entry := ⟨((0,0,2715),(2172,-1629,0),(-1629,-2172,0)),0,1,0⟩
/-- Rotation entry 4400 in the panel certificates modulo 181. -/
noncomputable def e181x4400 : Entry := ⟨((905,-362,2534),(-1810,1810,905),(-1810,-1991,362)),3,5,0⟩
/-- Rotation entry 4401 in the panel certificates modulo 181. -/
noncomputable def e181x4401 : Entry := ⟨((-905,1810,1810),(1810,1810,-905),(-1810,905,-1810)),1,0,0⟩
/-- Rotation entry 4402 in the panel certificates modulo 181. -/
noncomputable def e181x4402 : Entry :=
  ⟨((-1810,-905,-1810),(-905,-1810,1810),(-1810,1810,905)),3,0,0⟩
/-- Rotation entry 4403 in the panel certificates modulo 181. -/
noncomputable def e181x4403 : Entry :=
  ⟨((-1810,-905,1810),(-905,-1810,-1810),(1810,-1810,905)),4,0,0⟩
/-- Rotation entry 4404 in the panel certificates modulo 181. -/
noncomputable def e181x4404 : Entry := ⟨((-1810,1810,905),(1810,1991,-362),(905,-362,2534)),3,5,0⟩
/-- Rotation entry 4405 in the panel certificates modulo 181. -/
noncomputable def e181x4405 : Entry :=
  ⟨((-1810,-362,-1991),(1810,905,-1810),(905,-2534,-362)),4,5,0⟩
/-- Rotation entry 4406 in the panel certificates modulo 181. -/
noncomputable def e181x4406 : Entry := ⟨((-1991,362,-1810),(1810,905,-1810),(-362,2534,905)),4,1,0⟩
/-- Rotation entry 4407 in the panel certificates modulo 181. -/
noncomputable def e181x4407 : Entry :=
  ⟨((-1810,-362,-1991),(905,-2534,-362),(1810,905,-1810)),4,5,0⟩
/-- Rotation entry 4408 in the panel certificates modulo 181. -/
noncomputable def e181x4408 : Entry := ⟨((-2172,-1629,0),(1629,-2172,0),(0,0,-2715)),0,4,0⟩
/-- Rotation entry 4409 in the panel certificates modulo 181. -/
noncomputable def e181x4409 : Entry := ⟨((905,1810,-1810),(1810,-1810,-905),(1810,905,1810)),3,0,0⟩
/-- Rotation entry 4410 in the panel certificates modulo 181. -/
noncomputable def e181x4410 : Entry := ⟨((0,2715,0),(-2172,0,1629),(1629,0,2172)),0,2,0⟩
/-- Rotation entry 4411 in the panel certificates modulo 181. -/
noncomputable def e181x4411 : Entry := ⟨((-362,1810,1991),(905,-1810,1810),(2534,905,-362)),2,3,0⟩
/-- Rotation entry 4412 in the panel certificates modulo 181. -/
noncomputable def e181x4412 : Entry := ⟨((362,2534,-905),(-1991,-362,-1810),(-1810,905,1810)),2,4,0⟩
/-- Rotation entry 4413 in the panel certificates modulo 181. -/
noncomputable def e181x4413 : Entry := ⟨((360,180,-2685),(-2160,1635,-180),(1605,2160,360)),0,0,1⟩
/-- Rotation entry 4414 in the panel certificates modulo 181. -/
noncomputable def e181x4414 : Entry := ⟨((-2160,1635,180),(-360,-180,-2685),(1605,2160,-360)),0,0,2⟩
/-- Rotation entry 4415 in the panel certificates modulo 181. -/
noncomputable def e181x4415 : Entry := ⟨((2160,180,1635),(1605,360,-2160),(-360,2685,180)),0,0,4⟩
/-- Rotation entry 4416 in the panel certificates modulo 181. -/
noncomputable def e181x4416 : Entry := ⟨((-1605,2160,-360),(360,-180,-2685),(2160,1635,180)),0,0,7⟩
/-- Rotation entry 4417 in the panel certificates modulo 181. -/
noncomputable def e181x4417 : Entry := ⟨((-1605,2160,360),(-2160,-1635,180),(-360,180,-2685)),0,0,8⟩
/-- Rotation entry 4418 in the panel certificates modulo 181. -/
noncomputable def e181x4418 : Entry := ⟨((285,2700,0),(0,0,-2715),(-2700,285,0)),0,0,9⟩
/-- Rotation entry 4419 in the panel certificates modulo 181. -/
noncomputable def e181x4419 : Entry := ⟨((285,0,2700),(2700,0,-285),(0,2715,0)),0,0,10⟩
/-- Rotation entry 4420 in the panel certificates modulo 181. -/
noncomputable def e181x4420 : Entry := ⟨((-2160,1440,795),(285,1620,-2160),(1620,1635,1440)),0,0,17⟩
/-- Rotation entry 4421 in the panel certificates modulo 181. -/
noncomputable def e181x4421 : Entry :=
  ⟨((285,1620,2160),(2160,-1440,795),(-1620,-1635,1440)),0,0,18⟩
/-- Rotation entry 4422 in the panel certificates modulo 181. -/
noncomputable def e181x4422 : Entry :=
  ⟨((-1620,1440,1635),(-285,-2160,1620),(2160,795,1440)),0,0,19⟩
/-- Rotation entry 4423 in the panel certificates modulo 181. -/
noncomputable def e181x4423 : Entry :=
  ⟨((795,2160,1440),(-2160,-285,1620),(1440,-1620,1635)),0,0,28⟩
/-- Rotation entry 4424 in the panel certificates modulo 181. -/
noncomputable def e181x4424 : Entry := ⟨((180,360,2685),(1635,-2160,180),(2160,1605,-360)),0,0,30⟩
/-- Rotation entry 4425 in the panel certificates modulo 181. -/
noncomputable def e181x4425 : Entry :=
  ⟨((1440,-795,2160),(1635,-1440,-1620),(1620,2160,-285)),0,0,33⟩
/-- Rotation entry 4426 in the panel certificates modulo 181. -/
noncomputable def e181x4426 : Entry := ⟨((1635,-180,2160),(2160,360,-1605),(-180,2685,360)),0,0,36⟩
/-- Rotation entry 4427 in the panel certificates modulo 181. -/
noncomputable def e181x4427 : Entry :=
  ⟨((1440,795,2160),(-1635,-1440,1620),(-1620,2160,285)),0,0,39⟩
/-- Rotation entry 4428 in the panel certificates modulo 181. -/
noncomputable def e181x4428 : Entry := ⟨((1635,2160,180),(-180,360,-2685),(-2160,1605,360)),0,0,44⟩
/-- Rotation entry 4429 in the panel certificates modulo 181. -/
noncomputable def e181x4429 : Entry := ⟨((180,2160,1635),(-2685,360,-180),(-360,-1605,2160)),0,0,46⟩
/-- Rotation entry 4430 in the panel certificates modulo 181. -/
noncomputable def e181x4430 : Entry :=
  ⟨((-180,1635,2160),(-360,-2160,1605),(-2685,180,-360)),0,0,48⟩
/-- Rotation entry 4431 in the panel certificates modulo 181. -/
noncomputable def e181x4431 : Entry := ⟨((0,2700,285),(0,-285,2700),(-2715,0,0)),0,0,54⟩
/-- Rotation entry 4432 in the panel certificates modulo 181. -/
noncomputable def e181x4432 : Entry := ⟨((2280,1260,765),(1440,-2205,-660),(-315,-960,2520)),0,0,58⟩
/-- Rotation entry 4433 in the panel certificates modulo 181. -/
noncomputable def e181x4433 : Entry := ⟨((-2280,1260,765),(-315,960,-2520),(1440,2205,660)),0,0,59⟩
/-- Rotation entry 4434 in the panel certificates modulo 181. -/
noncomputable def e181x4434 : Entry := ⟨((-315,1440,2280),(2520,-660,765),(960,2205,-1260)),0,0,60⟩
/-- Rotation entry 4435 in the panel certificates modulo 181. -/
noncomputable def e181x4435 : Entry := ⟨((2520,960,315),(765,-1260,-2280),(-660,2205,-1440)),0,0,65⟩
/-- Rotation entry 4436 in the panel certificates modulo 181. -/
noncomputable def e181x4436 : Entry := ⟨((-660,1440,2205),(2520,-315,960),(765,2280,-1260)),0,0,69⟩
/-- Rotation entry 4437 in the panel certificates modulo 181. -/
noncomputable def e181x4437 : Entry :=
  ⟨((1260,2280,-765),(2205,-1440,-660),(-960,-315,-2520)),0,0,71⟩
/-- Rotation entry 4438 in the panel certificates modulo 181. -/
noncomputable def e181x4438 : Entry := ⟨((2205,-1260,-960),(660,-765,2520),(1440,2280,315)),0,0,73⟩
/-- Rotation entry 4439 in the panel certificates modulo 181. -/
noncomputable def e181x4439 : Entry := ⟨((-1260,765,2280),(-2205,660,-1440),(960,2520,-315)),0,0,74⟩
/-- Rotation entry 4440 in the panel certificates modulo 181. -/
noncomputable def e181x4440 : Entry :=
  ⟨((-1260,2280,-765),(-2205,-1440,-660),(-960,315,2520)),0,0,78⟩
/-- Rotation entry 4441 in the panel certificates modulo 181. -/
noncomputable def e181x4441 : Entry :=
  ⟨((-660,2520,-765),(1440,-315,-2280),(-2205,-960,-1260)),0,0,79⟩
/-- Rotation entry 4442 in the panel certificates modulo 181. -/
noncomputable def e181x4442 : Entry := ⟨((-1260,2280,765),(960,-315,2520),(2205,1440,-660)),0,0,80⟩
/-- Rotation entry 4443 in the panel certificates modulo 181. -/
noncomputable def e181x4443 : Entry := ⟨((660,765,2520),(-1440,2280,-315),(2205,1260,-960)),0,0,82⟩
/-- Rotation entry 4444 in the panel certificates modulo 181. -/
noncomputable def e181x4444 : Entry := ⟨((1440,315,2280),(-2205,960,1260),(660,2520,-765)),0,0,86⟩
/-- Rotation entry 4445 in the panel certificates modulo 181. -/
noncomputable def e181x4445 : Entry := ⟨((765,2280,1260),(-2520,315,960),(660,-1440,2205)),0,0,87⟩
/-- Rotation entry 4446 in the panel certificates modulo 181. -/
noncomputable def e181x4446 : Entry := ⟨((765,660,2520),(-1260,-2205,960),(-2280,1440,315)),0,0,89⟩
/-- Rotation entry 4447 in the panel certificates modulo 181. -/
noncomputable def e181x4447 : Entry := ⟨((-765,2520,-660),(2280,315,-1440),(1260,960,2205)),0,0,93⟩
/-- Rotation entry 4448 in the panel certificates modulo 181. -/
noncomputable def e181x4448 : Entry :=
  ⟨((-315,2520,-960),(1440,-660,-2205),(-2280,-765,-1260)),0,0,96⟩
/-- Rotation entry 4449 in the panel certificates modulo 181. -/
noncomputable def e181x4449 : Entry :=
  ⟨((-960,2205,1260),(-2520,-660,-765),(315,1440,-2280)),0,0,99⟩
/-- Rotation entry 4450 in the panel certificates modulo 181. -/
noncomputable def e181x4450 : Entry := ⟨((315,960,2520),(-1440,2205,-660),(2280,1260,-765)),0,0,100⟩
/-- Rotation entry 4451 in the panel certificates modulo 181. -/
noncomputable def e181x4451 : Entry := ⟨((2520,-765,660),(960,1260,-2205),(315,2280,1440)),0,0,102⟩
/-- Rotation entry 4452 in the panel certificates modulo 181. -/
noncomputable def e181x4452 : Entry := ⟨((-900,2475,660),(-660,-900,2475),(2475,660,900)),0,0,120⟩
/-- Rotation entry 4453 in the panel certificates modulo 181. -/
noncomputable def e181x4453 : Entry :=
  ⟨((2160,675,-1500),(-1200,2340,-675),(1125,1200,2160)),0,0,123⟩
/-- Rotation entry 4454 in the panel certificates modulo 181. -/
noncomputable def e181x4454 : Entry :=
  ⟨((675,2340,-1200),(2160,-1200,-1125),(-1500,-675,-2160)),0,0,128⟩
/-- Rotation entry 4455 in the panel certificates modulo 181. -/
noncomputable def e181x4455 : Entry :=
  ⟨((675,1200,2340),(1500,-2160,675),(-2160,-1125,1200)),0,0,129⟩
/-- Rotation entry 4456 in the panel certificates modulo 181. -/
noncomputable def e181x4456 : Entry :=
  ⟨((-675,1200,2340),(-2160,1125,-1200),(1500,2160,-675)),0,0,132⟩
/-- Rotation entry 4457 in the panel certificates modulo 181. -/
noncomputable def e181x4457 : Entry :=
  ⟨((-1260,555,2340),(1980,-1260,1365),(1365,2340,180)),0,0,146⟩
/-- Rotation entry 4458 in the panel certificates modulo 181. -/
noncomputable def e181x4458 : Entry :=
  ⟨((1365,1260,1980),(-2340,555,1260),(180,-2340,1365)),0,0,147⟩
/-- Rotation entry 4459 in the panel certificates modulo 181. -/
noncomputable def e181x4459 : Entry :=
  ⟨((180,1365,2340),(-1365,-1980,1260),(2340,-1260,555)),0,0,150⟩
/-- Rotation entry 4460 in the panel certificates modulo 181. -/
noncomputable def e181x4460 : Entry :=
  ⟨((-1980,1365,-1260),(-1365,180,2340),(1260,2340,555)),0,0,152⟩
/-- Rotation entry 4461 in the panel certificates modulo 181. -/
noncomputable def e181x4461 : Entry :=
  ⟨((1980,1260,1365),(1365,-2340,180),(-1260,-555,2340)),0,0,153⟩
/-- Rotation entry 4462 in the panel certificates modulo 181. -/
noncomputable def e181x4462 : Entry :=
  ⟨((-1365,1260,1980),(-180,-2340,1365),(2340,555,1260)),0,0,154⟩
/-- Rotation entry 4463 in the panel certificates modulo 181. -/
noncomputable def e181x4463 : Entry := ⟨((765,2580,360),(-1620,765,-2040),(-2040,360,1755)),0,0,159⟩
/-- Rotation entry 4464 in the panel certificates modulo 181. -/
noncomputable def e181x4464 : Entry := ⟨((360,2040,1755),(-765,-1620,2040),(2580,-765,360)),0,0,160⟩
/-- Rotation entry 4465 in the panel certificates modulo 181. -/
noncomputable def e181x4465 : Entry :=
  ⟨((2040,360,1755),(-1620,-765,2040),(765,-2580,-360)),0,0,166⟩
/-- Rotation entry 4466 in the panel certificates modulo 181. -/
noncomputable def e181x4466 : Entry := ⟨((1620,765,2040),(765,-2580,360),(-2040,-360,1755)),0,0,167⟩
/-- Rotation entry 4467 in the panel certificates modulo 181. -/
noncomputable def e181x4467 : Entry := ⟨((-1620,2040,-765),(-765,360,2580),(2040,1755,360)),0,0,169⟩
/-- Rotation entry 4468 in the panel certificates modulo 181. -/
noncomputable def e181x4468 : Entry := ⟨((360,765,2580),(1755,-2040,360),(2040,1620,-765)),0,0,171⟩
/-- Rotation entry 4469 in the panel certificates modulo 181. -/
noncomputable def e181x4469 : Entry := ⟨((2040,1620,765),(-360,-765,2580),(-1755,2040,360)),0,0,173⟩
/-- Rotation entry 4470 in the panel certificates modulo 181. -/
noncomputable def e181x4470 : Entry :=
  ⟨((360,2580,765),(-2040,765,-1620),(-1755,-360,2040)),0,0,177⟩
/-- Rotation entry 4471 in the panel certificates modulo 181. -/
noncomputable def e181x4471 : Entry :=
  ⟨((2030,-1490,1015),(490,-1015,-2470),(1735,2030,-490)),4,0,3⟩
/-- Rotation entry 4472 in the panel certificates modulo 181. -/
noncomputable def e181x4472 : Entry := ⟨((-665,1790,-1930),(-110,1970,1865),(2630,535,-410)),4,0,6⟩
/-- Rotation entry 4473 in the panel certificates modulo 181. -/
noncomputable def e181x4473 : Entry :=
  ⟨((1990,-745,-1690),(455,-2210,1510),(1790,1390,1495)),4,0,13⟩
/-- Rotation entry 4474 in the panel certificates modulo 181. -/
noncomputable def e181x4474 : Entry := ⟨((455,1510,-2210),(-1990,1690,745),(1790,1495,1390)),4,0,15⟩
/-- Rotation entry 4475 in the panel certificates modulo 181. -/
noncomputable def e181x4475 : Entry :=
  ⟨((2210,1510,-455),(-1390,1495,-1790),(745,-1690,-1990)),4,0,25⟩
/-- Rotation entry 4476 in the panel certificates modulo 181. -/
noncomputable def e181x4476 : Entry :=
  ⟨((425,1090,-2450),(-410,-2425,-1150),(2650,-550,215)),4,0,31⟩
/-- Rotation entry 4477 in the panel certificates modulo 181. -/
noncomputable def e181x4477 : Entry :=
  ⟨((1510,455,2210),(1690,-1990,-745),(1495,1790,-1390)),4,0,32⟩
/-- Rotation entry 4478 in the panel certificates modulo 181. -/
noncomputable def e181x4478 : Entry := ⟨((1930,1790,665),(-410,-535,2630),(-1865,1970,110)),4,0,38⟩
/-- Rotation entry 4479 in the panel certificates modulo 181. -/
noncomputable def e181x4479 : Entry := ⟨((670,2615,290),(-2585,710,-430),(490,170,-2665)),4,0,41⟩
/-- Rotation entry 4480 in the panel certificates modulo 181. -/
noncomputable def e181x4480 : Entry := ⟨((425,2650,-410),(-2450,215,-1150),(-1090,550,2425)),4,0,66⟩
/-- Rotation entry 4481 in the panel certificates modulo 181. -/
noncomputable def e181x4481 : Entry :=
  ⟨((-590,2135,-1570),(-2615,-730,-10),(-430,1510,2215)),4,0,67⟩
/-- Rotation entry 4482 in the panel certificates modulo 181. -/
noncomputable def e181x4482 : Entry := ⟨((2135,1570,-590),(-730,10,-2615),(-1510,2215,430)),4,0,72⟩
/-- Rotation entry 4483 in the panel certificates modulo 181. -/
noncomputable def e181x4483 : Entry :=
  ⟨((950,910,-2375),(-2215,-950,-1250),(-1250,2375,410)),4,0,84⟩
/-- Rotation entry 4484 in the panel certificates modulo 181. -/
noncomputable def e181x4484 : Entry :=
  ⟨((2105,-290,1690),(-1610,-1255,1790),(-590,2390,1145)),4,0,92⟩
/-- Rotation entry 4485 in the panel certificates modulo 181. -/
noncomputable def e181x4485 : Entry :=
  ⟨((-1145,2390,590),(-1790,-1255,1610),(1690,290,2105)),4,0,98⟩
/-- Rotation entry 4486 in the panel certificates modulo 181. -/
noncomputable def e181x4486 : Entry :=
  ⟨((535,2270,-1390),(-1130,-1090,-2215),(2410,-1015,-730)),4,0,109⟩
/-- Rotation entry 4487 in the panel certificates modulo 181. -/
noncomputable def e181x4487 : Entry :=
  ⟨((-215,1790,2030),(-2390,830,-985),(-1270,-1865,1510)),4,0,110⟩
/-- Rotation entry 4488 in the panel certificates modulo 181. -/
noncomputable def e181x4488 : Entry :=
  ⟨((2215,-1090,1130),(730,-1015,-2410),(1390,2270,-535)),4,0,111⟩
/-- Rotation entry 4489 in the panel certificates modulo 181. -/
noncomputable def e181x4489 : Entry := ⟨((2590,665,470),(-770,1490,2135),(-265,2170,-1610)),4,0,118⟩
/-- Rotation entry 4490 in the panel certificates modulo 181. -/
noncomputable def e181x4490 : Entry := ⟨((665,910,2470),(-2470,-665,910),(-910,2470,-665)),4,0,119⟩
/-- Rotation entry 4491 in the panel certificates modulo 181. -/
noncomputable def e181x4491 : Entry :=
  ⟨((985,2030,-1510),(-2390,215,-1270),(-830,1790,1865)),4,0,121⟩
/-- Rotation entry 4492 in the panel certificates modulo 181. -/
noncomputable def e181x4492 : Entry :=
  ⟨((-215,2390,-1270),(-1790,830,1865),(-2030,-985,-1510)),4,0,122⟩
/-- Rotation entry 4493 in the panel certificates modulo 181. -/
noncomputable def e181x4493 : Entry := ⟨((430,590,2615),(2215,-1570,-10),(1510,2135,-730)),4,0,135⟩
/-- Rotation entry 4494 in the panel certificates modulo 181. -/
noncomputable def e181x4494 : Entry :=
  ⟨((-1570,2215,10),(-2135,-1510,-730),(590,430,-2615)),4,0,140⟩
/-- Rotation entry 4495 in the panel certificates modulo 181. -/
noncomputable def e181x4495 : Entry :=
  ⟨((1090,1895,1610),(-1810,1810,-905),(-1705,-710,1990)),4,0,142⟩
/-- Rotation entry 4496 in the panel certificates modulo 181. -/
noncomputable def e181x4496 : Entry := ⟨((-250,535,2650),(-1225,2350,-590),(2410,1250,-25)),4,0,145⟩
/-- Rotation entry 4497 in the panel certificates modulo 181. -/
noncomputable def e181x4497 : Entry :=
  ⟨((-250,2650,535),(-1225,-590,2350),(-2410,25,-1250)),4,0,151⟩
/-- Rotation entry 4498 in the panel certificates modulo 181. -/
noncomputable def e181x4498 : Entry :=
  ⟨((905,1810,1810),(-1990,-710,1705),(1610,-1895,1090)),4,0,157⟩
/-- Rotation entry 4499 in the panel certificates modulo 181. -/
noncomputable def e181x4499 : Entry :=
  ⟨((2215,-10,-1570),(-430,-2615,-590),(1510,-730,2135)),4,0,158⟩
/-- Rotation entry 4500 in the panel certificates modulo 181. -/
noncomputable def e181x4500 : Entry :=
  ⟨((1735,1610,-1330),(1330,-2185,-910),(-1610,-70,-2185)),4,0,161⟩
/-- Rotation entry 4501 in the panel certificates modulo 181. -/
noncomputable def e181x4501 : Entry := ⟨((310,2090,-1705),(-2695,310,-110),(110,1705,2110)),4,0,163⟩
/-- Rotation entry 4502 in the panel certificates modulo 181. -/
noncomputable def e181x4502 : Entry := ⟨((1610,1330,1735),(-2185,910,1330),(70,-2185,1610)),4,0,178⟩
/-- Rotation entry 4503 in the panel certificates modulo 181. -/
noncomputable def e181x4503 : Entry := ⟨((1251,1932,1440),(1068,-1899,1620),(-2160,180,1635)),0,4,5⟩
/-- Rotation entry 4504 in the panel certificates modulo 181. -/
noncomputable def e181x4504 : Entry := ⟨((-2124,1557,660),(432,1524,-2205),(1635,1620,1440)),0,4,42⟩
/-- Rotation entry 4505 in the panel certificates modulo 181. -/
noncomputable def e181x4505 : Entry :=
  ⟨((1416,1512,-1755),(-837,-1584,-2040),(2160,-1605,360)),0,4,43⟩
/-- Rotation entry 4506 in the panel certificates modulo 181. -/
noncomputable def e181x4506 : Entry := ⟨((396,747,2580),(-2685,180,360),(72,2604,-765)),0,4,47⟩
/-- Rotation entry 4507 in the panel certificates modulo 181. -/
noncomputable def e181x4507 : Entry :=
  ⟨((1368,-549,2280),(1851,-1368,-1440),(1440,2280,-315)),0,4,83⟩
/-- Rotation entry 4508 in the panel certificates modulo 181. -/
noncomputable def e181x4508 : Entry := ⟨((1467,744,-2160),(-2280,315,-1440),(-144,2592,795)),0,4,88⟩
/-- Rotation entry 4509 in the panel certificates modulo 181. -/
noncomputable def e181x4509 : Entry := ⟨((2280,-765,-1260),(963,-984,2340),(1116,2412,555)),0,4,101⟩
/-- Rotation entry 4510 in the panel certificates modulo 181. -/
noncomputable def e181x4510 : Entry := ⟨((1200,-675,2340),(-2196,828,1365),(1053,2496,180)),0,4,115⟩
/-- Rotation entry 4511 in the panel certificates modulo 181. -/
noncomputable def e181x4511 : Entry :=
  ⟨((-1125,1200,2160),(-1008,1944,-1605),(2256,1467,360)),0,4,126⟩
/-- Rotation entry 4512 in the panel certificates modulo 181. -/
noncomputable def e181x4512 : Entry :=
  ⟨((1365,1980,1260),(1764,-1827,960),(1548,336,-2205)),0,4,144⟩
/-- Rotation entry 4513 in the panel certificates modulo 181. -/
noncomputable def e181x4513 : Entry :=
  ⟨((1365,180,2340),(2196,-1053,-1200),(828,2496,-675)),0,4,149⟩
/-- Rotation entry 4514 in the panel certificates modulo 181. -/
noncomputable def e181x4514 : Entry := ⟨((-555,2340,-1260),(-1116,963,2280),(2412,984,765)),0,4,156⟩
/-- Rotation entry 4515 in the panel certificates modulo 181. -/
noncomputable def e181x4515 : Entry :=
  ⟨((-936,2523,360),(-1848,-936,1755),(-1755,-360,-2040)),0,4,174⟩
/-- Rotation entry 4516 in the panel certificates modulo 181. -/
noncomputable def e181x4516 : Entry :=
  ⟨((-360,1755,2040),(-2523,-936,360),(936,-1848,1755)),0,4,180⟩
/-- Rotation entry 4517 in the panel certificates modulo 181. -/
noncomputable def e181x4517 : Entry := ⟨((2030,-215,-1790),(118,-2674,455),(1799,418,1990)),4,4,113⟩
/-- Rotation entry 4518 in the panel certificates modulo 181. -/
noncomputable def e181x4518 : Entry := ⟨((1810,1810,905),(1810,-905,-1810),(-905,1810,-1810)),2,0,0⟩
/-- Rotation entry 4519 in the panel certificates modulo 181. -/
noncomputable def e181x4519 : Entry := ⟨((0,0,2715),(2172,-1629,0),(1629,2172,0)),0,1,0⟩
/-- Rotation entry 4520 in the panel certificates modulo 181. -/
noncomputable def e181x4520 : Entry := ⟨((360,2160,1605),(2685,-180,-360),(180,-1635,2160)),0,0,47⟩
/-- Rotation entry 4521 in the panel certificates modulo 181. -/
noncomputable def e181x4521 : Entry := ⟨((1260,2205,960),(2280,-1440,315),(765,660,-2520)),0,0,67⟩
/-- Rotation entry 4522 in the panel certificates modulo 181. -/
noncomputable def e181x4522 : Entry := ⟨((-2205,960,1260),(1440,315,2280),(660,2520,-765)),0,0,86⟩
/-- Rotation entry 4523 in the panel certificates modulo 181. -/
noncomputable def e181x4523 : Entry :=
  ⟨((-1500,2160,675),(-2160,-1125,-1200),(-675,-1200,2340)),0,0,111⟩
/-- Rotation entry 4524 in the panel certificates modulo 181. -/
noncomputable def e181x4524 : Entry := ⟨((900,2475,660),(2475,-660,-900),(660,-900,2475)),0,0,121⟩
/-- Rotation entry 4525 in the panel certificates modulo 181. -/
noncomputable def e181x4525 : Entry :=
  ⟨((-555,2340,1260),(2340,-180,1365),(-1260,-1365,1980)),0,0,138⟩
/-- Rotation entry 4526 in the panel certificates modulo 181. -/
noncomputable def e181x4526 : Entry :=
  ⟨((-2340,1260,555),(-180,-1365,2340),(1365,1980,1260)),0,0,144⟩
/-- Rotation entry 4527 in the panel certificates modulo 181. -/
noncomputable def e181x4527 : Entry := ⟨((-2040,1755,360),(-1620,-2040,765),(765,360,2580)),0,0,168⟩
/-- Rotation entry 4528 in the panel certificates modulo 181. -/
noncomputable def e181x4528 : Entry :=
  ⟨((-490,1015,2470),(-1735,-2030,490),(-2030,1490,-1015)),4,0,3⟩
/-- Rotation entry 4529 in the panel certificates modulo 181. -/
noncomputable def e181x4529 : Entry := ⟨((430,2585,710),(290,670,-2615),(-2665,490,-170)),4,0,23⟩
/-- Rotation entry 4530 in the panel certificates modulo 181. -/
noncomputable def e181x4530 : Entry :=
  ⟨((-1390,1495,-1790),(-2210,-1510,455),(-745,1690,1990)),4,0,25⟩
/-- Rotation entry 4531 in the panel certificates modulo 181. -/
noncomputable def e181x4531 : Entry := ⟨((215,550,2650),(2450,1090,-425),(-1150,2425,-410)),4,0,27⟩
/-- Rotation entry 4532 in the panel certificates modulo 181. -/
noncomputable def e181x4532 : Entry :=
  ⟨((-410,2630,-535),(1865,-110,-1970),(-1930,-665,-1790)),4,0,44⟩
/-- Rotation entry 4533 in the panel certificates modulo 181. -/
noncomputable def e181x4533 : Entry :=
  ⟨((-1510,1495,1690),(-455,1790,-1990),(2210,1390,745)),4,0,55⟩
/-- Rotation entry 4534 in the panel certificates modulo 181. -/
noncomputable def e181x4534 : Entry := ⟨((2650,425,410),(215,-2450,1150),(-550,1090,2425)),4,0,73⟩
/-- Rotation entry 4535 in the panel certificates modulo 181. -/
noncomputable def e181x4535 : Entry := ⟨((-1090,2425,550),(425,-410,2650),(-2450,-1150,215)),4,0,88⟩
/-- Rotation entry 4536 in the panel certificates modulo 181. -/
noncomputable def e181x4536 : Entry :=
  ⟨((1790,1990,-455),(-1390,745,-2210),(1495,-1690,-1510)),4,0,90⟩
/-- Rotation entry 4537 in the panel certificates modulo 181. -/
noncomputable def e181x4537 : Entry :=
  ⟨((-830,1865,1790),(-2390,-1270,215),(985,-1510,2030)),4,0,106⟩
/-- Rotation entry 4538 in the panel certificates modulo 181. -/
noncomputable def e181x4538 : Entry := ⟨((-10,1570,2215),(-730,-2135,1510),(2615,-590,430)),4,0,143⟩
/-- Rotation entry 4539 in the panel certificates modulo 181. -/
noncomputable def e181x4539 : Entry := ⟨((1510,-730,2135),(2215,-10,-1570),(430,2615,590)),4,0,158⟩
/-- Rotation entry 4540 in the panel certificates modulo 181. -/
noncomputable def e181x4540 : Entry :=
  ⟨((-910,1330,2185),(1330,-1735,1610),(2185,1610,-70)),4,0,166⟩
/-- Rotation entry 4541 in the panel certificates modulo 181. -/
noncomputable def e181x4541 : Entry :=
  ⟨((1610,1735,1330),(-2185,1330,910),(-70,-1610,2185)),4,0,172⟩
/-- Rotation entry 4542 in the panel certificates modulo 181. -/
noncomputable def e181x4542 : Entry :=
  ⟨((1251,1932,-1440),(2160,-180,1635),(1068,-1899,-1620)),0,4,6⟩
/-- Rotation entry 4543 in the panel certificates modulo 181. -/
noncomputable def e181x4543 : Entry :=
  ⟨((1620,1440,-1635),(-1068,-1251,-2160),(-1899,1932,-180)),0,4,13⟩
/-- Rotation entry 4544 in the panel certificates modulo 181. -/
noncomputable def e181x4544 : Entry :=
  ⟨((2133,756,-1500),(444,-2592,-675),(-1620,285,-2160)),0,4,31⟩
/-- Rotation entry 4545 in the panel certificates modulo 181. -/
noncomputable def e181x4545 : Entry := ⟨((0,2700,-285),(2172,-171,-1620),(-1629,-228,-2160)),0,4,53⟩
/-- Rotation entry 4546 in the panel certificates modulo 181. -/
noncomputable def e181x4546 : Entry := ⟨((-2280,765,1260),(963,-984,2340),(1116,2412,555)),0,4,101⟩
/-- Rotation entry 4547 in the panel certificates modulo 181. -/
noncomputable def e181x4547 : Entry :=
  ⟨((1827,1764,960),(1980,-1365,-1260),(-336,1548,-2205)),0,4,142⟩
/-- Rotation entry 4548 in the panel certificates modulo 181. -/
noncomputable def e181x4548 : Entry := ⟨((2580,360,-765),(171,-2628,-660),(828,-579,2520)),0,4,181⟩
/-- Rotation entry 4549 in the panel certificates modulo 181. -/
noncomputable def e181x4549 : Entry :=
  ⟨((-118,2674,-455),(2030,-215,-1790),(-1799,-418,-1990)),4,4,113⟩
/-- Rotation entry 4550 in the panel certificates modulo 181. -/
noncomputable def e181x4550 : Entry := ⟨((-1810,1810,-905),(-362,905,2534),(1991,1810,-362)),4,2,0⟩
/-- Rotation entry 4551 in the panel certificates modulo 181. -/
noncomputable def e181x4551 : Entry := ⟨((-360,2685,-180),(2160,180,-1635),(1605,360,2160)),0,0,3⟩
/-- Rotation entry 4552 in the panel certificates modulo 181. -/
noncomputable def e181x4552 : Entry := ⟨((0,2715,0),(-2700,0,-285),(-285,0,2700)),0,0,11⟩
/-- Rotation entry 4553 in the panel certificates modulo 181. -/
noncomputable def e181x4553 : Entry :=
  ⟨((1440,1620,-1635),(2160,-285,1620),(-795,2160,1440)),0,0,21⟩
/-- Rotation entry 4554 in the panel certificates modulo 181. -/
noncomputable def e181x4554 : Entry :=
  ⟨((-1440,1635,-1620),(2160,1620,-285),(-795,1440,2160)),0,0,23⟩
/-- Rotation entry 4555 in the panel certificates modulo 181. -/
noncomputable def e181x4555 : Entry :=
  ⟨((-2160,1620,285),(-1440,-1635,-1620),(-795,-1440,2160)),0,0,25⟩
/-- Rotation entry 4556 in the panel certificates modulo 181. -/
noncomputable def e181x4556 : Entry :=
  ⟨((-1635,1620,-1440),(-1440,-2160,-795),(-1620,285,2160)),0,0,32⟩
/-- Rotation entry 4557 in the panel certificates modulo 181. -/
noncomputable def e181x4557 : Entry := ⟨((-180,360,2685),(-1635,-2160,180),(2160,-1605,360)),0,0,43⟩
/-- Rotation entry 4558 in the panel certificates modulo 181. -/
noncomputable def e181x4558 : Entry := ⟨((-360,1605,2160),(2685,360,180),(180,-2160,1635)),0,0,52⟩
/-- Rotation entry 4559 in the panel certificates modulo 181. -/
noncomputable def e181x4559 : Entry := ⟨((0,2700,285),(0,285,-2700),(-2715,0,0)),0,0,54⟩
/-- Rotation entry 4560 in the panel certificates modulo 181. -/
noncomputable def e181x4560 : Entry := ⟨((1440,-660,2205),(-2280,-765,1260),(-315,2520,960)),0,0,62⟩
/-- Rotation entry 4561 in the panel certificates modulo 181. -/
noncomputable def e181x4561 : Entry := ⟨((960,315,2520),(2205,-1440,-660),(-1260,-2280,765)),0,0,71⟩
/-- Rotation entry 4562 in the panel certificates modulo 181. -/
noncomputable def e181x4562 : Entry := ⟨((660,-765,2520),(2205,-1260,-960),(1440,2280,315)),0,0,73⟩
/-- Rotation entry 4563 in the panel certificates modulo 181. -/
noncomputable def e181x4563 : Entry := ⟨((-960,2520,-315),(-2205,-660,1440),(1260,765,2280)),0,0,75⟩
/-- Rotation entry 4564 in the panel certificates modulo 181. -/
noncomputable def e181x4564 : Entry :=
  ⟨((-1440,2280,315),(-2205,-1260,-960),(-660,-765,2520)),0,0,76⟩
/-- Rotation entry 4565 in the panel certificates modulo 181. -/
noncomputable def e181x4565 : Entry := ⟨((-660,765,2520),(-1440,-2280,315),(2205,-1260,960)),0,0,83⟩
/-- Rotation entry 4566 in the panel certificates modulo 181. -/
noncomputable def e181x4566 : Entry := ⟨((315,960,2520),(1440,-2205,660),(2280,1260,-765)),0,0,100⟩
/-- Rotation entry 4567 in the panel certificates modulo 181. -/
noncomputable def e181x4567 : Entry :=
  ⟨((1200,2160,1125),(2340,-675,-1200),(675,-1500,2160)),0,0,108⟩
/-- Rotation entry 4568 in the panel certificates modulo 181. -/
noncomputable def e181x4568 : Entry :=
  ⟨((-1200,1125,-2160),(-2340,-1200,675),(-675,2160,1500)),0,0,109⟩
/-- Rotation entry 4569 in the panel certificates modulo 181. -/
noncomputable def e181x4569 : Entry := ⟨((-900,-660,2475),(2475,-900,660),(660,2475,900)),0,0,119⟩
/-- Rotation entry 4570 in the panel certificates modulo 181. -/
noncomputable def e181x4570 : Entry :=
  ⟨((1125,1200,2160),(2160,675,-1500),(1200,-2340,675)),0,0,123⟩
/-- Rotation entry 4571 in the panel certificates modulo 181. -/
noncomputable def e181x4571 : Entry :=
  ⟨((-2340,-180,1365),(-1260,1365,-1980),(555,2340,1260)),0,0,135⟩
/-- Rotation entry 4572 in the panel certificates modulo 181. -/
noncomputable def e181x4572 : Entry :=
  ⟨((-1365,2340,180),(1980,1260,-1365),(1260,555,2340)),0,0,139⟩
/-- Rotation entry 4573 in the panel certificates modulo 181. -/
noncomputable def e181x4573 : Entry :=
  ⟨((-180,1365,-2340),(2340,1260,555),(-1365,1980,1260)),0,0,141⟩
/-- Rotation entry 4574 in the panel certificates modulo 181. -/
noncomputable def e181x4574 : Entry :=
  ⟨((-1260,1980,-1365),(2340,1365,-180),(-555,1260,2340)),0,0,155⟩
/-- Rotation entry 4575 in the panel certificates modulo 181. -/
noncomputable def e181x4575 : Entry :=
  ⟨((-1620,2040,765),(-765,360,-2580),(-2040,-1755,360)),0,0,163⟩
/-- Rotation entry 4576 in the panel certificates modulo 181. -/
noncomputable def e181x4576 : Entry := ⟨((-1755,360,2040),(360,-2580,765),(2040,765,1620)),0,0,175⟩
/-- Rotation entry 4577 in the panel certificates modulo 181. -/
noncomputable def e181x4577 : Entry := ⟨((-360,2040,-1755),(2580,765,360),(-765,1620,2040)),0,0,182⟩
/-- Rotation entry 4578 in the panel certificates modulo 181. -/
noncomputable def e181x4578 : Entry := ⟨((2215,1550,-250),(-1550,2090,-775),(-250,775,2590)),4,0,5⟩
/-- Rotation entry 4579 in the panel certificates modulo 181. -/
noncomputable def e181x4579 : Entry :=
  ⟨((410,1930,-1865),(-535,-1790,-1970),(-2630,665,110)),4,0,80⟩
/-- Rotation entry 4580 in the panel certificates modulo 181. -/
noncomputable def e181x4580 : Entry :=
  ⟨((745,2210,-1390),(-1990,-455,-1790),(-1690,1510,1495)),4,0,85⟩
/-- Rotation entry 4581 in the panel certificates modulo 181. -/
noncomputable def e181x4581 : Entry := ⟨((1865,1930,-410),(1970,-1790,535),(110,-665,-2630)),4,0,94⟩
/-- Rotation entry 4582 in the panel certificates modulo 181. -/
noncomputable def e181x4582 : Entry :=
  ⟨((2030,985,1510),(215,-2390,1270),(1790,-830,-1865)),4,0,122⟩
/-- Rotation entry 4583 in the panel certificates modulo 181. -/
noncomputable def e181x4583 : Entry :=
  ⟨((1090,1895,1610),(1705,710,-1990),(1810,-1810,905)),4,0,142⟩
/-- Rotation entry 4584 in the panel certificates modulo 181. -/
noncomputable def e181x4584 : Entry :=
  ⟨((-25,2650,-590),(-1250,-535,-2350),(-2410,250,1225)),4,0,162⟩
/-- Rotation entry 4585 in the panel certificates modulo 181. -/
noncomputable def e181x4585 : Entry := ⟨((-2110,1705,-110),(110,310,2695),(1705,2090,-310)),4,0,164⟩
/-- Rotation entry 4586 in the panel certificates modulo 181. -/
noncomputable def e181x4586 : Entry :=
  ⟨((1130,535,2410),(2215,-1390,-730),(1090,2270,-1015)),4,0,165⟩
/-- Rotation entry 4587 in the panel certificates modulo 181. -/
noncomputable def e181x4587 : Entry := ⟨((-2160,1635,-180),(1500,1836,-1323),(675,1152,2364)),0,6,1⟩
/-- Rotation entry 4588 in the panel certificates modulo 181. -/
noncomputable def e181x4588 : Entry := ⟨((360,2685,-180),(-2580,396,747),(-765,-72,-2604)),0,6,6⟩
/-- Rotation entry 4589 in the panel certificates modulo 181. -/
noncomputable def e181x4589 : Entry := ⟨((-285,2160,1620),(0,-1629,2172),(2700,228,171)),0,6,13⟩
/-- Rotation entry 4590 in the panel certificates modulo 181. -/
noncomputable def e181x4590 : Entry := ⟨((285,2160,1620),(2700,-228,-171),(0,-1629,2172)),0,6,20⟩
/-- Rotation entry 4591 in the panel certificates modulo 181. -/
noncomputable def e181x4591 : Entry :=
  ⟨((180,1899,-1932),(2160,1068,1251),(-1635,1620,1440)),0,6,31⟩
/-- Rotation entry 4592 in the panel certificates modulo 181. -/
noncomputable def e181x4592 : Entry :=
  ⟨((-1440,1932,-1251),(-1620,-1899,-1068),(1635,-180,-2160)),0,6,35⟩
/-- Rotation entry 4593 in the panel certificates modulo 181. -/
noncomputable def e181x4593 : Entry :=
  ⟨((-180,1899,-1932),(-1635,-1620,-1440),(-2160,1068,1251)),0,6,42⟩
/-- Rotation entry 4594 in the panel certificates modulo 181. -/
noncomputable def e181x4594 : Entry := ⟨((0,2331,1392),(0,-1392,2331),(2715,0,0)),0,6,53⟩
/-- Rotation entry 4595 in the panel certificates modulo 181. -/
noncomputable def e181x4595 : Entry := ⟨((2520,987,-216),(960,-2520,-315),(315,-216,2688)),0,6,81⟩
/-- Rotation entry 4596 in the panel certificates modulo 181. -/
noncomputable def e181x4596 : Entry :=
  ⟨((315,2520,-960),(-2520,-69,-1008),(-960,1008,2331)),0,6,101⟩
/-- Rotation entry 4597 in the panel certificates modulo 181. -/
noncomputable def e181x4597 : Entry :=
  ⟨((-180,2496,-1053),(1365,-828,-2196),(-2340,-675,-1200)),0,6,113⟩
/-- Rotation entry 4598 in the panel certificates modulo 181. -/
noncomputable def e181x4598 : Entry :=
  ⟨((1620,2133,-444),(285,-756,-2592),(-2160,1500,-675)),0,6,118⟩
/-- Rotation entry 4599 in the panel certificates modulo 181. -/
noncomputable def e181x4599 : Entry :=
  ⟨((2160,-675,1500),(1635,1152,-1836),(-180,2364,1323)),0,6,126⟩
/-- Rotation entry 4600 in the panel certificates modulo 181. -/
noncomputable def e181x4600 : Entry :=
  ⟨((-1200,1053,2196),(-2340,180,-1365),(675,2496,-828)),0,6,138⟩
/-- Rotation entry 4601 in the panel certificates modulo 181. -/
noncomputable def e181x4601 : Entry :=
  ⟨((1260,1539,1848),(1365,1260,-1980),(1980,-1848,189)),0,6,145⟩
/-- Rotation entry 4602 in the panel certificates modulo 181. -/
noncomputable def e181x4602 : Entry :=
  ⟨((-1260,2340,555),(-2280,-963,-1116),(-765,-984,2412)),0,6,149⟩
/-- Rotation entry 4603 in the panel certificates modulo 181. -/
noncomputable def e181x4603 : Entry := ⟨((-360,765,2580),(-2685,72,-396),(180,2604,-747)),0,6,178⟩
/-- Rotation entry 4604 in the panel certificates modulo 181. -/
noncomputable def e181x4604 : Entry :=
  ⟨((1260,1188,2091),(-765,-2040,1620),(-2280,1341,612)),0,6,180⟩
/-- Rotation entry 4605 in the panel certificates modulo 181. -/
noncomputable def e181x4605 : Entry :=
  ⟨((-1260,1188,2091),(765,-2040,1620),(-2280,-1341,-612)),0,6,181⟩
/-- Rotation entry 4606 in the panel certificates modulo 181. -/
noncomputable def e181x4606 : Entry :=
  ⟨((2350,1334,263),(1250,-1913,-1466),(535,-1390,2270)),4,6,134⟩
/-- Rotation entry 4607 in the panel certificates modulo 181. -/
noncomputable def e181x4607 : Entry :=
  ⟨((-2160,1635,-180),(360,180,-2685),(-1605,-2160,-360)),0,0,1⟩
/-- Rotation entry 4608 in the panel certificates modulo 181. -/
noncomputable def e181x4608 : Entry :=
  ⟨((-2160,180,1635),(-360,-2685,-180),(-1605,360,-2160)),0,0,5⟩
/-- Rotation entry 4609 in the panel certificates modulo 181. -/
noncomputable def e181x4609 : Entry := ⟨((0,0,2715),(2700,285,0),(-285,2700,0)),0,0,12⟩
/-- Rotation entry 4610 in the panel certificates modulo 181. -/
noncomputable def e181x4610 : Entry :=
  ⟨((-2160,285,1620),(-1440,-1620,-1635),(795,-2160,1440)),0,0,22⟩
/-- Rotation entry 4611 in the panel certificates modulo 181. -/
noncomputable def e181x4611 : Entry := ⟨((1440,1635,-1620),(2160,-1620,285),(795,1440,2160)),0,0,26⟩
/-- Rotation entry 4612 in the panel certificates modulo 181. -/
noncomputable def e181x4612 : Entry :=
  ⟨((795,2160,1440),(1440,-1620,1635),(-2160,-285,1620)),0,0,28⟩
/-- Rotation entry 4613 in the panel certificates modulo 181. -/
noncomputable def e181x4613 : Entry :=
  ⟨((-1635,-180,2160),(-2160,360,-1605),(-180,-2685,-360)),0,0,37⟩
/-- Rotation entry 4614 in the panel certificates modulo 181. -/
noncomputable def e181x4614 : Entry :=
  ⟨((-1620,-285,2160),(-1635,-1620,-1440),(-1440,2160,-795)),0,0,42⟩
/-- Rotation entry 4615 in the panel certificates modulo 181. -/
noncomputable def e181x4615 : Entry :=
  ⟨((-1260,-960,2205),(-2280,-315,-1440),(-765,2520,660)),0,0,63⟩
/-- Rotation entry 4616 in the panel certificates modulo 181. -/
noncomputable def e181x4616 : Entry :=
  ⟨((660,2205,-1440),(-765,-1260,-2280),(-2520,960,315)),0,0,68⟩
/-- Rotation entry 4617 in the panel certificates modulo 181. -/
noncomputable def e181x4617 : Entry :=
  ⟨((-1440,-315,2280),(-660,-2520,-765),(2205,-960,1260)),0,0,72⟩
/-- Rotation entry 4618 in the panel certificates modulo 181. -/
noncomputable def e181x4618 : Entry := ⟨((1260,765,2280),(2205,660,-1440),(960,-2520,315)),0,0,75⟩
/-- Rotation entry 4619 in the panel certificates modulo 181. -/
noncomputable def e181x4619 : Entry :=
  ⟨((1260,-765,2280),(-960,-2520,-315),(-2205,660,1440)),0,0,84⟩
/-- Rotation entry 4620 in the panel certificates modulo 181. -/
noncomputable def e181x4620 : Entry :=
  ⟨((-960,-315,2520),(-1260,-2280,-765),(-2205,1440,-660)),0,0,85⟩
/-- Rotation entry 4621 in the panel certificates modulo 181. -/
noncomputable def e181x4621 : Entry :=
  ⟨((1200,-1125,2160),(-2340,-1200,675),(-675,2160,1500)),0,0,109⟩
/-- Rotation entry 4622 in the panel certificates modulo 181. -/
noncomputable def e181x4622 : Entry :=
  ⟨((675,-1200,2340),(2160,-1125,-1200),(1500,2160,675)),0,0,110⟩
/-- Rotation entry 4623 in the panel certificates modulo 181. -/
noncomputable def e181x4623 : Entry :=
  ⟨((-675,-1500,2160),(-2340,-675,-1200),(-1200,2160,1125)),0,0,113⟩
/-- Rotation entry 4624 in the panel certificates modulo 181. -/
noncomputable def e181x4624 : Entry :=
  ⟨((-2160,1500,-675),(-1125,-2160,-1200),(-1200,-675,2340)),0,0,118⟩
/-- Rotation entry 4625 in the panel certificates modulo 181. -/
noncomputable def e181x4625 : Entry := ⟨((900,-660,2475),(660,-2475,-900),(-2475,-900,660)),0,0,122⟩
/-- Rotation entry 4626 in the panel certificates modulo 181. -/
noncomputable def e181x4626 : Entry :=
  ⟨((-1200,1125,2160),(-2340,-1200,-675),(675,-2160,1500)),0,0,131⟩
/-- Rotation entry 4627 in the panel certificates modulo 181. -/
noncomputable def e181x4627 : Entry :=
  ⟨((-1260,1980,1365),(-555,1260,-2340),(2340,1365,180)),0,0,137⟩
/-- Rotation entry 4628 in the panel certificates modulo 181. -/
noncomputable def e181x4628 : Entry :=
  ⟨((-1260,-555,2340),(1365,-2340,180),(1980,1260,1365)),0,0,153⟩
/-- Rotation entry 4629 in the panel certificates modulo 181. -/
noncomputable def e181x4629 : Entry :=
  ⟨((-2340,1365,-180),(-555,-1260,-2340),(-1260,-1980,1365)),0,0,158⟩
/-- Rotation entry 4630 in the panel certificates modulo 181. -/
noncomputable def e181x4630 : Entry :=
  ⟨((-2580,360,765),(-765,-2040,-1620),(-360,1755,-2040)),0,0,161⟩
/-- Rotation entry 4631 in the panel certificates modulo 181. -/
noncomputable def e181x4631 : Entry := ⟨((765,-1620,2040),(2580,765,-360),(-360,2040,1755)),0,0,165⟩
/-- Rotation entry 4632 in the panel certificates modulo 181. -/
noncomputable def e181x4632 : Entry :=
  ⟨((-2580,765,360),(-765,-1620,-2040),(360,2040,-1755)),0,0,179⟩
/-- Rotation entry 4633 in the panel certificates modulo 181. -/
noncomputable def e181x4633 : Entry := ⟨((360,-2040,1755),(2580,765,360),(-765,1620,2040)),0,0,182⟩
/-- Rotation entry 4634 in the panel certificates modulo 181. -/
noncomputable def e181x4634 : Entry := ⟨((1610,2135,470),(-265,770,-2590),(-2170,1490,665)),1,0,13⟩
/-- Rotation entry 4635 in the panel certificates modulo 181. -/
noncomputable def e181x4635 : Entry :=
  ⟨((265,2590,-770),(2170,-665,-1490),(-1610,-470,-2135)),1,0,15⟩
/-- Rotation entry 4636 in the panel certificates modulo 181. -/
noncomputable def e181x4636 : Entry := ⟨((710,2585,-430),(2615,-670,290),(170,-490,-2665)),1,0,16⟩
/-- Rotation entry 4637 in the panel certificates modulo 181. -/
noncomputable def e181x4637 : Entry :=
  ⟨((-1790,1390,1495),(-455,-2210,1510),(1990,745,1690)),1,0,20⟩
/-- Rotation entry 4638 in the panel certificates modulo 181. -/
noncomputable def e181x4638 : Entry :=
  ⟨((745,1990,1690),(-1390,1790,-1495),(2210,455,-1510)),1,0,27⟩
/-- Rotation entry 4639 in the panel certificates modulo 181. -/
noncomputable def e181x4639 : Entry := ⟨((470,1610,2135),(665,-2170,1490),(-2590,-265,770)),1,0,31⟩
/-- Rotation entry 4640 in the panel certificates modulo 181. -/
noncomputable def e181x4640 : Entry := ⟨((410,-535,2630),(1930,-1790,-665),(1865,1970,110)),1,0,35⟩
/-- Rotation entry 4641 in the panel certificates modulo 181. -/
noncomputable def e181x4641 : Entry := ⟨((-1790,-665,1930),(535,-2630,-410),(1970,110,1865)),1,0,45⟩
/-- Rotation entry 4642 in the panel certificates modulo 181. -/
noncomputable def e181x4642 : Entry := ⟨((775,2590,250),(-2090,775,-1550),(-1550,250,2215)),1,0,49⟩
/-- Rotation entry 4643 in the panel certificates modulo 181. -/
noncomputable def e181x4643 : Entry :=
  ⟨((-1810,1895,710),(905,1610,-1990),(-1810,-1090,-1705)),1,0,53⟩
/-- Rotation entry 4644 in the panel certificates modulo 181. -/
noncomputable def e181x4644 : Entry := ⟨((985,2530,10),(-770,310,-2585),(2410,-935,-830)),1,0,65⟩
/-- Rotation entry 4645 in the panel certificates modulo 181. -/
noncomputable def e181x4645 : Entry :=
  ⟨((-1390,2210,-745),(-1495,-1510,-1690),(-1790,-455,1990)),1,0,69⟩
/-- Rotation entry 4646 in the panel certificates modulo 181. -/
noncomputable def e181x4646 : Entry := ⟨((-2135,1570,-590),(-730,-10,2615),(1510,2215,430)),1,0,77⟩
/-- Rotation entry 4647 in the panel certificates modulo 181. -/
noncomputable def e181x4647 : Entry := ⟨((985,10,2530),(2410,-830,-935),(-770,-2585,310)),1,0,94⟩
/-- Rotation entry 4648 in the panel certificates modulo 181. -/
noncomputable def e181x4648 : Entry := ⟨((-410,2650,-425),(1150,-215,-2450),(2425,550,1090)),1,0,98⟩
/-- Rotation entry 4649 in the panel certificates modulo 181. -/
noncomputable def e181x4649 : Entry := ⟨((410,2375,1250),(2375,-910,950),(1250,950,-2215)),1,0,101⟩
/-- Rotation entry 4650 in the panel certificates modulo 181. -/
noncomputable def e181x4650 : Entry :=
  ⟨((830,1790,1865),(-985,2030,-1510),(2390,215,-1270)),1,0,120⟩
/-- Rotation entry 4651 in the panel certificates modulo 181. -/
noncomputable def e181x4651 : Entry := ⟨((-290,2665,430),(670,490,-2585),(-2615,-170,-710)),1,0,124⟩
/-- Rotation entry 4652 in the panel certificates modulo 181. -/
noncomputable def e181x4652 : Entry := ⟨((770,2135,1490),(-265,1610,-2170),(-2590,470,665)),1,0,126⟩
/-- Rotation entry 4653 in the panel certificates modulo 181. -/
noncomputable def e181x4653 : Entry :=
  ⟨((2410,730,1015),(1130,-2215,-1090),(-535,-1390,2270)),1,0,127⟩
/-- Rotation entry 4654 in the panel certificates modulo 181. -/
noncomputable def e181x4654 : Entry :=
  ⟨((-2215,1130,-1090),(-1390,-535,2270),(730,2410,1015)),1,0,128⟩
/-- Rotation entry 4655 in the panel certificates modulo 181. -/
noncomputable def e181x4655 : Entry :=
  ⟨((-665,2590,-470),(2170,265,-1610),(-1490,-770,-2135)),1,0,132⟩
/-- Rotation entry 4656 in the panel certificates modulo 181. -/
noncomputable def e181x4656 : Entry :=
  ⟨((215,2030,1790),(2390,-985,830),(-1270,-1510,1865)),1,0,133⟩
/-- Rotation entry 4657 in the panel certificates modulo 181. -/
noncomputable def e181x4657 : Entry :=
  ⟨((-1610,2170,265),(-2135,-1490,-770),(-470,-665,2590)),1,0,134⟩
/-- Rotation entry 4658 in the panel certificates modulo 181. -/
noncomputable def e181x4658 : Entry := ⟨((-2135,1510,730),(-590,430,-2615),(1570,2215,10)),1,0,145⟩
/-- Rotation entry 4659 in the panel certificates modulo 181. -/
noncomputable def e181x4659 : Entry :=
  ⟨((1810,-905,1810),(-1895,-1610,1090),(-710,1990,1705)),1,0,147⟩
/-- Rotation entry 4660 in the panel certificates modulo 181. -/
noncomputable def e181x4660 : Entry := ⟨((-1610,70,2185),(1735,-1610,1330),(1330,2185,910)),1,0,164⟩
/-- Rotation entry 4661 in the panel certificates modulo 181. -/
noncomputable def e181x4661 : Entry := ⟨((250,1225,2410),(2650,-590,25),(535,2350,-1250)),1,0,172⟩
/-- Rotation entry 4662 in the panel certificates modulo 181. -/
noncomputable def e181x4662 : Entry := ⟨((1225,250,2410),(2350,535,-1250),(-590,2650,25)),1,0,180⟩
/-- Rotation entry 4663 in the panel certificates modulo 181. -/
noncomputable def e181x4663 : Entry :=
  ⟨((2215,730,1390),(1130,-2410,-535),(1090,1015,-2270)),1,0,181⟩
/-- Rotation entry 4664 in the panel certificates modulo 181. -/
noncomputable def e181x4664 : Entry := ⟨((-1090,-425,2450),(550,-2650,-215),(2425,410,1150)),3,0,15⟩
/-- Rotation entry 4665 in the panel certificates modulo 181. -/
noncomputable def e181x4665 : Entry := ⟨((-2135,1610,-470),(1490,2170,665),(-770,-265,2590)),3,0,27⟩
/-- Rotation entry 4666 in the panel certificates modulo 181. -/
noncomputable def e181x4666 : Entry := ⟨((1495,1790,1390),(1690,-1990,745),(1510,455,-2210)),3,0,31⟩
/-- Rotation entry 4667 in the panel certificates modulo 181. -/
noncomputable def e181x4667 : Entry :=
  ⟨((1690,1790,-1145),(-2105,1610,-590),(290,1255,2390)),3,0,35⟩
/-- Rotation entry 4668 in the panel certificates modulo 181. -/
noncomputable def e181x4668 : Entry :=
  ⟨((1015,-490,2470),(-2030,-1735,490),(-1490,2030,1015)),3,0,45⟩
/-- Rotation entry 4669 in the panel certificates modulo 181. -/
noncomputable def e181x4669 : Entry :=
  ⟨((-1790,1145,1690),(1610,-590,2105),(-1255,-2390,290)),3,0,46⟩
/-- Rotation entry 4670 in the panel certificates modulo 181. -/
noncomputable def e181x4670 : Entry :=
  ⟨((-1970,1865,-110),(-1790,-1930,-665),(535,410,-2630)),3,0,49⟩
/-- Rotation entry 4671 in the panel certificates modulo 181. -/
noncomputable def e181x4671 : Entry :=
  ⟨((-1810,1705,-1090),(-1810,-710,1895),(905,1990,1610)),3,0,53⟩
/-- Rotation entry 4672 in the panel certificates modulo 181. -/
noncomputable def e181x4672 : Entry :=
  ⟨((-910,-950,2375),(-950,-2215,-1250),(-2375,1250,-410)),3,0,65⟩
/-- Rotation entry 4673 in the panel certificates modulo 181. -/
noncomputable def e181x4673 : Entry :=
  ⟨((2210,1270,935),(1430,-935,-2110),(-665,2210,-1430)),3,0,77⟩
/-- Rotation entry 4674 in the panel certificates modulo 181. -/
noncomputable def e181x4674 : Entry := ⟨((310,2585,-770),(2530,-10,985),(-935,830,2410)),3,0,80⟩
/-- Rotation entry 4675 in the panel certificates modulo 181. -/
noncomputable def e181x4675 : Entry := ⟨((1430,2110,935),(-665,1430,-2210),(-2210,935,1270)),3,0,82⟩
/-- Rotation entry 4676 in the panel certificates modulo 181. -/
noncomputable def e181x4676 : Entry := ⟨((935,1270,2210),(1430,-2210,665),(-2110,-935,1430)),3,0,88⟩
/-- Rotation entry 4677 in the panel certificates modulo 181. -/
noncomputable def e181x4677 : Entry := ⟨((-985,2530,-10),(-2410,-935,830),(770,310,2585)),3,0,90⟩
/-- Rotation entry 4678 in the panel certificates modulo 181. -/
noncomputable def e181x4678 : Entry :=
  ⟨((-1790,455,1990),(1495,-1510,1690),(-1390,-2210,-745)),3,0,94⟩
/-- Rotation entry 4679 in the panel certificates modulo 181. -/
noncomputable def e181x4679 : Entry :=
  ⟨((1090,1130,2215),(1015,-2410,730),(-2270,-535,1390)),3,0,126⟩
/-- Rotation entry 4680 in the panel certificates modulo 181. -/
noncomputable def e181x4680 : Entry :=
  ⟨((-1510,1270,1865),(-985,-2390,830),(2030,-215,1790)),3,0,127⟩
/-- Rotation entry 4681 in the panel certificates modulo 181. -/
noncomputable def e181x4681 : Entry :=
  ⟨((2170,1610,265),(665,-470,-2590),(-1490,2135,-770)),3,0,128⟩
/-- Rotation entry 4682 in the panel certificates modulo 181. -/
noncomputable def e181x4682 : Entry := ⟨((1250,2410,-25),(535,-250,2650),(-2350,1225,590)),3,0,138⟩
/-- Rotation entry 4683 in the panel certificates modulo 181. -/
noncomputable def e181x4683 : Entry := ⟨((985,770,2410),(2530,-310,-935),(10,2585,-830)),3,0,145⟩
/-- Rotation entry 4684 in the panel certificates modulo 181. -/
noncomputable def e181x4684 : Entry := ⟨((2410,1250,25),(250,-535,2650),(-1225,2350,590)),3,0,147⟩
/-- Rotation entry 4685 in the panel certificates modulo 181. -/
noncomputable def e181x4685 : Entry :=
  ⟨((-1810,1810,905),(710,1705,-1990),(1895,1090,1610)),3,0,151⟩
/-- Rotation entry 4686 in the panel certificates modulo 181. -/
noncomputable def e181x4686 : Entry :=
  ⟨((-730,2215,-1390),(1015,-1090,-2270),(2410,1130,535)),3,0,172⟩
/-- Rotation entry 4687 in the panel certificates modulo 181. -/
noncomputable def e181x4687 : Entry :=
  ⟨((-310,2695,110),(-1705,-110,-2110),(2090,310,-1705)),3,0,178⟩
/-- Rotation entry 4688 in the panel certificates modulo 181. -/
noncomputable def e181x4688 : Entry :=
  ⟨((1705,2090,310),(2110,-1705,-110),(-110,-310,2695)),3,0,181⟩
/-- Rotation entry 4689 in the panel certificates modulo 181. -/
noncomputable def e181x4689 : Entry := ⟨((-285,2160,1620),(756,-1500,2133),(-2592,-675,444)),0,2,13⟩
/-- Rotation entry 4690 in the panel certificates modulo 181. -/
noncomputable def e181x4690 : Entry :=
  ⟨((1524,2205,432),(-1620,1440,-1635),(1557,-660,-2124)),0,2,20⟩
/-- Rotation entry 4691 in the panel certificates modulo 181. -/
noncomputable def e181x4691 : Entry := ⟨((-171,2700,-228),(2172,0,-1629),(-1620,-285,-2160)),0,2,41⟩
/-- Rotation entry 4692 in the panel certificates modulo 181. -/
noncomputable def e181x4692 : Entry := ⟨((-72,765,2604),(2685,-360,180),(396,2580,-747)),0,2,46⟩
/-- Rotation entry 4693 in the panel certificates modulo 181. -/
noncomputable def e181x4693 : Entry := ⟨((-69,2520,1008),(-2520,315,-960),(-1008,-960,2331)),0,2,69⟩
/-- Rotation entry 4694 in the panel certificates modulo 181. -/
noncomputable def e181x4694 : Entry :=
  ⟨((-432,1635,2124),(1524,-1620,1557),(-2205,-1440,660)),0,2,80⟩
/-- Rotation entry 4695 in the panel certificates modulo 181. -/
noncomputable def e181x4695 : Entry :=
  ⟨((1548,-1365,1764),(-2205,-1260,960),(-336,1980,1827)),0,2,82⟩
/-- Rotation entry 4696 in the panel certificates modulo 181. -/
noncomputable def e181x4696 : Entry :=
  ⟨((1392,2205,756),(-756,1260,-2283),(2205,-960,-1260)),0,2,86⟩
/-- Rotation entry 4697 in the panel certificates modulo 181. -/
noncomputable def e181x4697 : Entry :=
  ⟨((-1368,-1440,1851),(2280,-315,1440),(-549,2280,1368)),0,2,88⟩
/-- Rotation entry 4698 in the panel certificates modulo 181. -/
noncomputable def e181x4698 : Entry := ⟨((957,900,2376),(-324,-2475,1068),(2520,-660,-765)),0,2,98⟩
/-- Rotation entry 4699 in the panel certificates modulo 181. -/
noncomputable def e181x4699 : Entry :=
  ⟨((-2280,765,1260),(-612,1620,-2091),(1341,2040,1188)),0,2,101⟩
/-- Rotation entry 4700 in the panel certificates modulo 181. -/
noncomputable def e181x4700 : Entry :=
  ⟨((-1584,2205,-12),(-2013,-1440,1116),(-900,-660,-2475)),0,2,106⟩
/-- Rotation entry 4701 in the panel certificates modulo 181. -/
noncomputable def e181x4701 : Entry := ⟨((2475,660,900),(324,-2520,957),(-1068,765,2376)),0,2,120⟩
/-- Rotation entry 4702 in the panel certificates modulo 181. -/
noncomputable def e181x4702 : Entry :=
  ⟨((1323,-180,2364),(-1500,-2160,675),(-1836,1635,1152)),0,2,132⟩
/-- Rotation entry 4703 in the panel certificates modulo 181. -/
noncomputable def e181x4703 : Entry := ⟨((-675,2340,-1200),(2628,555,-396),(96,1260,2403)),0,2,133⟩
/-- Rotation entry 4704 in the panel certificates modulo 181. -/
noncomputable def e181x4704 : Entry :=
  ⟨((1467,360,2256),(1944,-1605,-1008),(-1200,-2160,1125)),0,2,134⟩
/-- Rotation entry 4705 in the panel certificates modulo 181. -/
noncomputable def e181x4705 : Entry :=
  ⟨((-555,2340,1260),(-396,1200,-2403),(-2628,-675,96)),0,2,138⟩
/-- Rotation entry 4706 in the panel certificates modulo 181. -/
noncomputable def e181x4706 : Entry :=
  ⟨((-1980,1365,1260),(189,1980,-1848),(1848,1260,1539)),0,2,142⟩
/-- Rotation entry 4707 in the panel certificates modulo 181. -/
noncomputable def e181x4707 : Entry :=
  ⟨((-1980,-1365,1260),(1848,-1260,1539),(-189,1980,1848)),0,2,149⟩
/-- Rotation entry 4708 in the panel certificates modulo 181. -/
noncomputable def e181x4708 : Entry :=
  ⟨((2340,1260,-555),(-984,765,-2412),(-963,2280,1116)),0,2,151⟩
/-- Rotation entry 4709 in the panel certificates modulo 181. -/
noncomputable def e181x4709 : Entry := ⟨((-396,2685,72),(2580,360,765),(747,180,-2604)),0,2,164⟩
/-- Rotation entry 4710 in the panel certificates modulo 181. -/
noncomputable def e181x4710 : Entry :=
  ⟨((-72,2685,-396),(765,-360,-2580),(-2604,-180,-747)),0,2,169⟩
/-- Rotation entry 4711 in the panel certificates modulo 181. -/
noncomputable def e181x4711 : Entry :=
  ⟨((936,-360,2523),(-1755,-2040,360),(1848,-1755,-936)),0,2,178⟩
/-- Rotation entry 4712 in the panel certificates modulo 181. -/
noncomputable def e181x4712 : Entry :=
  ⟨((-1200,864,2277),(-2160,795,-1440),(-1125,-2448,336)),0,5,13⟩
/-- Rotation entry 4713 in the panel certificates modulo 181. -/
noncomputable def e181x4713 : Entry :=
  ⟨((-2160,-795,1440),(-1200,-864,-2277),(-1125,2448,-336)),0,5,20⟩
/-- Rotation entry 4714 in the panel certificates modulo 181. -/
noncomputable def e181x4714 : Entry :=
  ⟨((-1635,-1620,1440),(2160,-1068,1251),(-180,1899,1932)),0,5,41⟩
/-- Rotation entry 4715 in the panel certificates modulo 181. -/
noncomputable def e181x4715 : Entry :=
  ⟨((-2040,1584,837),(-1755,-1512,-1416),(360,1605,-2160)),0,5,46⟩
/-- Rotation entry 4716 in the panel certificates modulo 181. -/
noncomputable def e181x4716 : Entry :=
  ⟨((1620,612,2091),(2040,-1341,-1188),(-765,-2280,1260)),0,5,69⟩
/-- Rotation entry 4717 in the panel certificates modulo 181. -/
noncomputable def e181x4717 : Entry := ⟨((-555,-1116,2412),(1260,-2280,-765),(2340,963,984)),0,5,80⟩
/-- Rotation entry 4718 in the panel certificates modulo 181. -/
noncomputable def e181x4718 : Entry := ⟨((-2475,1068,324),(-660,-765,-2520),(900,2376,-957)),0,5,82⟩
/-- Rotation entry 4719 in the panel certificates modulo 181. -/
noncomputable def e181x4719 : Entry := ⟨((2475,1116,-12),(660,-1440,2205),(-900,2013,1584)),0,5,87⟩
/-- Rotation entry 4720 in the panel certificates modulo 181. -/
noncomputable def e181x4720 : Entry :=
  ⟨((1980,1827,336),(1260,-960,-2205),(-1365,1764,-1548)),0,5,88⟩
/-- Rotation entry 4721 in the panel certificates modulo 181. -/
noncomputable def e181x4721 : Entry := ⟨((660,2205,1440),(2475,-12,-1116),(-900,1584,-2013)),0,5,90⟩
/-- Rotation entry 4722 in the panel certificates modulo 181. -/
noncomputable def e181x4722 : Entry := ⟨((315,-1440,2280),(2280,1368,549),(-1440,1851,1368)),0,5,98⟩
/-- Rotation entry 4723 in the panel certificates modulo 181. -/
noncomputable def e181x4723 : Entry :=
  ⟨((1440,660,2205),(-1620,-1557,1524),(-1635,2124,432)),0,5,101⟩
/-- Rotation entry 4724 in the panel certificates modulo 181. -/
noncomputable def e181x4724 : Entry :=
  ⟨((2205,-12,1584),(-660,-2475,900),(-1440,1116,2013)),0,5,106⟩
/-- Rotation entry 4725 in the panel certificates modulo 181. -/
noncomputable def e181x4725 : Entry :=
  ⟨((1605,1944,-1008),(-2160,1200,-1125),(-360,1467,2256)),0,5,114⟩
/-- Rotation entry 4726 in the panel certificates modulo 181. -/
noncomputable def e181x4726 : Entry := ⟨((765,2376,1068),(660,900,-2475),(-2520,957,-324)),0,5,120⟩
/-- Rotation entry 4727 in the panel certificates modulo 181. -/
noncomputable def e181x4727 : Entry := ⟨((285,-756,2592),(1620,2133,444),(-2160,1500,675)),0,5,124⟩
/-- Rotation entry 4728 in the panel certificates modulo 181. -/
noncomputable def e181x4728 : Entry := ⟨((795,2448,864),(1440,336,-2277),(2160,-1125,1200)),0,5,132⟩
/-- Rotation entry 4729 in the panel certificates modulo 181. -/
noncomputable def e181x4729 : Entry :=
  ⟨((-1365,-828,2196),(-2340,675,-1200),(180,2496,1053)),0,5,134⟩
/-- Rotation entry 4730 in the panel certificates modulo 181. -/
noncomputable def e181x4730 : Entry :=
  ⟨((-2205,1548,-336),(1260,1365,-1980),(960,1764,1827)),0,5,138⟩
/-- Rotation entry 4731 in the panel certificates modulo 181. -/
noncomputable def e181x4731 : Entry :=
  ⟨((-1260,2340,-555),(-765,-984,-2412),(2280,963,-1116)),0,5,143⟩
/-- Rotation entry 4732 in the panel certificates modulo 181. -/
noncomputable def e181x4732 : Entry := ⟨((1365,180,2340),(-180,-2691,312),(-2340,312,1341)),0,5,149⟩
/-- Rotation entry 4733 in the panel certificates modulo 181. -/
noncomputable def e181x4733 : Entry :=
  ⟨((-1365,1980,-1260),(-1260,-1848,-1539),(-1980,-189,1848)),0,5,151⟩
/-- Rotation entry 4734 in the panel certificates modulo 181. -/
noncomputable def e181x4734 : Entry :=
  ⟨((-765,2040,1620),(-1260,1188,-2091),(-2280,-1341,612)),0,5,164⟩
/-- Rotation entry 4735 in the panel certificates modulo 181. -/
noncomputable def e181x4735 : Entry := ⟨((660,2628,-171),(765,-360,-2580),(2520,-579,828)),0,5,169⟩
/-- Rotation entry 4736 in the panel certificates modulo 181. -/
noncomputable def e181x4736 : Entry :=
  ⟨((-2040,1620,-765),(-765,-1836,-1848),(-1620,-1173,1836)),0,5,178⟩
/-- Rotation entry 4737 in the panel certificates modulo 181. -/
noncomputable def e181x4737 : Entry :=
  ⟨((-2160,-1416,837),(-1605,1512,-1584),(-360,1755,2040)),0,5,180⟩
/-- Rotation entry 4738 in the panel certificates modulo 181. -/
noncomputable def e181x4738 : Entry := ⟨((457,2590,-674),(2674,-470,7),(-110,-665,-2630)),1,2,87⟩
/-- Rotation entry 4739 in the panel certificates modulo 181. -/
noncomputable def e181x4739 : Entry :=
  ⟨((-950,2215,-1250),(-697,-1510,-2146),(-2446,-430,1097)),1,2,90⟩
/-- Rotation entry 4740 in the panel certificates modulo 181. -/
noncomputable def e181x4740 : Entry :=
  ⟨((-1463,310,2266),(490,-2585,670),(-2234,-770,-1337)),1,2,114⟩
/-- Rotation entry 4741 in the panel certificates modulo 181. -/
noncomputable def e181x4741 : Entry :=
  ⟨((-2470,14,1127),(-665,-2210,-1430),(910,-1577,2014)),1,5,86⟩
/-- Rotation entry 4742 in the panel certificates modulo 181. -/
noncomputable def e181x4742 : Entry := ⟨((2375,-410,1250),(-1306,-425,2342),(158,2650,569)),3,2,87⟩
/-- Rotation entry 4743 in the panel certificates modulo 181. -/
noncomputable def e181x4743 : Entry :=
  ⟨((1342,2135,1006),(-770,1490,-2135),(2231,-770,-1342)),3,2,124⟩
/-- Rotation entry 4744 in the panel certificates modulo 181. -/
noncomputable def e181x4744 : Entry :=
  ⟨((-2086,1255,1202),(-1735,-1610,-1330),(98,-1790,2039)),3,2,180⟩
/-- Rotation entry 4745 in the panel certificates modulo 181. -/
noncomputable def e181x4745 : Entry := ⟨((-2665,430,290),(290,2494,-1033),(430,983,2494)),3,5,133⟩
/-- Rotation entry 4746 in the panel certificates modulo 181. -/
noncomputable def e181x4746 : Entry :=
  ⟨((-1610,2078,679),(-590,-1225,2350),(-2105,-1246,-1178)),3,5,142⟩
/-- Rotation entry 4747 in the panel certificates modulo 181. -/
noncomputable def e181x4747 : Entry := ⟨((180,2160,1635),(-360,-1605,2160),(-2685,360,-180)),0,0,46⟩
/-- Rotation entry 4748 in the panel certificates modulo 181. -/
noncomputable def e181x4748 : Entry :=
  ⟨((1260,1980,1365),(555,1260,-2340),(2340,-1365,-180)),0,0,136⟩
/-- Rotation entry 4749 in the panel certificates modulo 181. -/
noncomputable def e181x4749 : Entry :=
  ⟨((-1365,180,2340),(1980,-1365,1260),(-1260,-2340,-555)),0,0,152⟩
/-- Rotation entry 4750 in the panel certificates modulo 181. -/
noncomputable def e181x4750 : Entry :=
  ⟨((745,1990,1690),(-2210,-455,1510),(1390,-1790,1495)),1,0,27⟩
/-- Rotation entry 4751 in the panel certificates modulo 181. -/
noncomputable def e181x4751 : Entry :=
  ⟨((-1690,1790,1145),(-2105,-1610,-590),(290,-1255,2390)),1,0,37⟩
/-- Rotation entry 4752 in the panel certificates modulo 181. -/
noncomputable def e181x4752 : Entry :=
  ⟨((-950,2215,-1250),(-2375,-1250,-410),(910,-950,-2375)),1,0,90⟩
/-- Rotation entry 4753 in the panel certificates modulo 181. -/
noncomputable def e181x4753 : Entry := ⟨((-2410,830,935),(-770,-2585,310),(985,10,2530)),1,0,94⟩
/-- Rotation entry 4754 in the panel certificates modulo 181. -/
noncomputable def e181x4754 : Entry := ⟨((-665,2470,910),(-910,665,-2470),(2470,910,-665)),1,0,105⟩
/-- Rotation entry 4755 in the panel certificates modulo 181. -/
noncomputable def e181x4755 : Entry :=
  ⟨((-1390,2270,-535),(-730,-1015,-2410),(-2215,-1090,1130)),1,0,110⟩
/-- Rotation entry 4756 in the panel certificates modulo 181. -/
noncomputable def e181x4756 : Entry := ⟨((910,2470,-665),(2470,-665,910),(665,-910,-2470)),1,0,122⟩
/-- Rotation entry 4757 in the panel certificates modulo 181. -/
noncomputable def e181x4757 : Entry := ⟨((-590,1225,2350),(2650,250,535),(25,2410,-1250)),1,0,149⟩
/-- Rotation entry 4758 in the panel certificates modulo 181. -/
noncomputable def e181x4758 : Entry :=
  ⟨((535,2350,-1250),(-250,-1225,-2410),(2650,-590,25)),1,0,172⟩
/-- Rotation entry 4759 in the panel certificates modulo 181. -/
noncomputable def e181x4759 : Entry := ⟨((2185,1330,910),(70,-1610,2185),(-1610,1735,1330)),1,0,177⟩
/-- Rotation entry 4760 in the panel certificates modulo 181. -/
noncomputable def e181x4760 : Entry := ⟨((-1865,1970,-110),(-1930,-1790,665),(410,535,2630)),3,0,37⟩
/-- Rotation entry 4761 in the panel certificates modulo 181. -/
noncomputable def e181x4761 : Entry := ⟨((-170,2615,-710),(490,-670,-2585),(2665,290,430)),3,0,110⟩
/-- Rotation entry 4762 in the panel certificates modulo 181. -/
noncomputable def e181x4762 : Entry :=
  ⟨((1610,2170,-265),(470,-665,-2590),(2135,-1490,770)),3,0,113⟩
/-- Rotation entry 4763 in the panel certificates modulo 181. -/
noncomputable def e181x4763 : Entry := ⟨((935,2530,-310),(830,10,2585),(-2410,985,770)),3,0,143⟩
/-- Rotation entry 4764 in the panel certificates modulo 181. -/
noncomputable def e181x4764 : Entry := ⟨((730,2135,1510),(10,-1570,2215),(-2615,590,430)),3,0,149⟩
/-- Rotation entry 4765 in the panel certificates modulo 181. -/
noncomputable def e181x4765 : Entry :=
  ⟨((-1705,310,2090),(-2110,-110,-1705),(-110,-2695,310)),3,0,165⟩
/-- Rotation entry 4766 in the panel certificates modulo 181. -/
noncomputable def e181x4766 : Entry := ⟨((310,110,2695),(1705,-2110,-110),(2090,1705,-310)),3,0,177⟩
/-- Rotation entry 4767 in the panel certificates modulo 181. -/
noncomputable def e181x4767 : Entry := ⟨((795,2160,-1440),(-2448,1125,336),(864,1200,2277)),0,2,27⟩
/-- Rotation entry 4768 in the panel certificates modulo 181. -/
noncomputable def e181x4768 : Entry :=
  ⟨((-1323,1500,1836),(-2364,-675,-1152),(180,2160,-1635)),0,2,45⟩
/-- Rotation entry 4769 in the panel certificates modulo 181. -/
noncomputable def e181x4769 : Entry := ⟨((-2475,660,-900),(-1068,-765,2376),(324,2520,957)),0,2,105⟩
/-- Rotation entry 4770 in the panel certificates modulo 181. -/
noncomputable def e181x4770 : Entry := ⟨((-96,1260,-2403),(-2628,555,396),(675,2340,1200)),0,2,114⟩
/-- Rotation entry 4771 in the panel certificates modulo 181. -/
noncomputable def e181x4771 : Entry := ⟨((1200,2340,-675),(2403,-1260,-96),(396,555,2628)),0,2,126⟩
/-- Rotation entry 4772 in the panel certificates modulo 181. -/
noncomputable def e181x4772 : Entry :=
  ⟨((-1200,2160,-1125),(2277,1440,336),(-864,795,2448)),0,2,127⟩
/-- Rotation entry 4773 in the panel certificates modulo 181. -/
noncomputable def e181x4773 : Entry := ⟨((1705,-710,1990),(1958,-430,-1831),(794,2585,242)),1,2,143⟩
/-- Rotation entry 4774 in the panel certificates modulo 181. -/
noncomputable def e181x4774 : Entry :=
  ⟨((-1882,770,1799),(1526,-985,2018),(-1225,-2410,-250)),1,2,165⟩
/-- Rotation entry 4775 in the panel certificates modulo 181. -/
noncomputable def e181x4775 : Entry :=
  ⟨((1162,1015,-2234),(-2441,730,-938),(250,2410,1225)),1,2,178⟩
/-- Rotation entry 4776 in the panel certificates modulo 181. -/
noncomputable def e181x4776 : Entry := ⟨((1810,-905,-1810),(1810,1810,905),(905,-1810,1810)),2,0,0⟩
/-- Rotation entry 4777 in the panel certificates modulo 181. -/
noncomputable def e181x4777 : Entry :=
  ⟨((-905,-1810,1810),(-1810,-905,-1810),(1810,-1810,-905)),3,0,0⟩
/-- Rotation entry 4778 in the panel certificates modulo 181. -/
noncomputable def e181x4778 : Entry :=
  ⟨((-905,-1810,-1810),(-1810,-905,1810),(-1810,1810,-905)),4,0,0⟩
/-- Rotation entry 4779 in the panel certificates modulo 181. -/
noncomputable def e181x4779 : Entry := ⟨((0,-2172,-1629),(2715,0,0),(0,-1629,2172)),0,6,0⟩
/-- Rotation entry 4780 in the panel certificates modulo 181. -/
noncomputable def e181x4780 : Entry := ⟨((-362,-1810,1991),(905,1810,1810),(-2534,905,362)),4,3,0⟩
/-- Rotation entry 4781 in the panel certificates modulo 181. -/
noncomputable def e181x4781 : Entry :=
  ⟨((2534,-362,-905),(362,-1991,1810),(-905,-1810,-1810)),4,4,0⟩
/-- Rotation entry 4782 in the panel certificates modulo 181. -/
noncomputable def e181x4782 : Entry := ⟨((360,-2685,180),(2160,180,-1635),(1605,360,2160)),0,0,3⟩
/-- Rotation entry 4783 in the panel certificates modulo 181. -/
noncomputable def e181x4783 : Entry := ⟨((-360,-2685,180),(-1605,360,2160),(2160,-180,1635)),0,0,6⟩
/-- Rotation entry 4784 in the panel certificates modulo 181. -/
noncomputable def e181x4784 : Entry := ⟨((-285,-2700,0),(-2700,285,0),(0,0,2715)),0,0,9⟩
/-- Rotation entry 4785 in the panel certificates modulo 181. -/
noncomputable def e181x4785 : Entry := ⟨((0,-2715,0),(-2700,0,285),(285,0,2700)),0,0,10⟩
/-- Rotation entry 4786 in the panel certificates modulo 181. -/
noncomputable def e181x4786 : Entry :=
  ⟨((-1620,-1440,-1635),(2160,-795,-1440),(-285,2160,-1620)),0,0,14⟩
/-- Rotation entry 4787 in the panel certificates modulo 181. -/
noncomputable def e181x4787 : Entry :=
  ⟨((-1440,-1620,-1635),(-2160,285,1620),(-795,2160,-1440)),0,0,22⟩
/-- Rotation entry 4788 in the panel certificates modulo 181. -/
noncomputable def e181x4788 : Entry :=
  ⟨((-2160,-1620,-285),(-795,1440,-2160),(-1440,1635,1620)),0,0,24⟩
/-- Rotation entry 4789 in the panel certificates modulo 181. -/
noncomputable def e181x4789 : Entry :=
  ⟨((-1620,-285,-2160),(1440,-2160,-795),(-1635,-1620,1440)),0,0,41⟩
/-- Rotation entry 4790 in the panel certificates modulo 181. -/
noncomputable def e181x4790 : Entry :=
  ⟨((-1635,-2160,180),(-180,360,2685),(-2160,1605,-360)),0,0,43⟩
/-- Rotation entry 4791 in the panel certificates modulo 181. -/
noncomputable def e181x4791 : Entry :=
  ⟨((-1635,-2160,-180),(-2160,1605,360),(180,-360,2685)),0,0,44⟩
/-- Rotation entry 4792 in the panel certificates modulo 181. -/
noncomputable def e181x4792 : Entry := ⟨((-360,-1605,2160),(180,2160,1635),(2685,-360,180)),0,0,46⟩
/-- Rotation entry 4793 in the panel certificates modulo 181. -/
noncomputable def e181x4793 : Entry :=
  ⟨((360,-2160,1605),(2685,180,-360),(-180,-1635,-2160)),0,0,49⟩
/-- Rotation entry 4794 in the panel certificates modulo 181. -/
noncomputable def e181x4794 : Entry :=
  ⟨((-1440,-660,2205),(-2280,765,-1260),(-315,-2520,-960)),0,0,55⟩
/-- Rotation entry 4795 in the panel certificates modulo 181. -/
noncomputable def e181x4795 : Entry := ⟨((765,-1260,-2280),(2520,960,315),(660,-2205,1440)),0,0,65⟩
/-- Rotation entry 4796 in the panel certificates modulo 181. -/
noncomputable def e181x4796 : Entry :=
  ⟨((-2280,-1440,315),(-765,660,-2520),(-1260,2205,960)),0,0,66⟩
/-- Rotation entry 4797 in the panel certificates modulo 181. -/
noncomputable def e181x4797 : Entry :=
  ⟨((-660,-2520,-765),(-2205,960,-1260),(-1440,-315,2280)),0,0,72⟩
/-- Rotation entry 4798 in the panel certificates modulo 181. -/
noncomputable def e181x4798 : Entry :=
  ⟨((-1260,-2280,-765),(-960,-315,2520),(2205,-1440,660)),0,0,85⟩
/-- Rotation entry 4799 in the panel certificates modulo 181. -/
noncomputable def e181x4799 : Entry :=
  ⟨((1260,-960,-2205),(-2280,315,-1440),(-765,-2520,660)),0,0,88⟩
/-- Rotation entry 4800 in the panel certificates modulo 181. -/
noncomputable def e181x4800 : Entry :=
  ⟨((660,-2205,-1440),(2520,960,-315),(-765,1260,-2280)),0,0,91⟩
/-- Rotation entry 4801 in the panel certificates modulo 181. -/
noncomputable def e181x4801 : Entry := ⟨((1260,-2205,960),(-765,660,2520),(2280,1440,315)),0,0,92⟩
/-- Rotation entry 4802 in the panel certificates modulo 181. -/
noncomputable def e181x4802 : Entry :=
  ⟨((-960,-2205,-1260),(2520,-660,-765),(315,-1440,2280)),0,0,98⟩
/-- Rotation entry 4803 in the panel certificates modulo 181. -/
noncomputable def e181x4803 : Entry := ⟨((900,-2475,660),(2475,660,-900),(-660,-900,-2475)),0,0,104⟩
/-- Rotation entry 4804 in the panel certificates modulo 181. -/
noncomputable def e181x4804 : Entry :=
  ⟨((-2340,-1200,675),(-1200,1125,-2160),(675,-2160,-1500)),0,0,109⟩
/-- Rotation entry 4805 in the panel certificates modulo 181. -/
noncomputable def e181x4805 : Entry :=
  ⟨((-2340,-675,-1200),(-675,-1500,2160),(1200,-2160,-1125)),0,0,113⟩
/-- Rotation entry 4806 in the panel certificates modulo 181. -/
noncomputable def e181x4806 : Entry :=
  ⟨((-2475,-900,660),(-900,660,-2475),(660,-2475,-900)),0,0,122⟩
/-- Rotation entry 4807 in the panel certificates modulo 181. -/
noncomputable def e181x4807 : Entry :=
  ⟨((-1500,-2160,675),(2160,-1125,1200),(-675,1200,2340)),0,0,132⟩
/-- Rotation entry 4808 in the panel certificates modulo 181. -/
noncomputable def e181x4808 : Entry :=
  ⟨((1260,-1980,-1365),(2340,1365,180),(555,-1260,2340)),0,0,137⟩
/-- Rotation entry 4809 in the panel certificates modulo 181. -/
noncomputable def e181x4809 : Entry :=
  ⟨((1365,-1980,-1260),(2340,1260,555),(180,-1365,2340)),0,0,141⟩
/-- Rotation entry 4810 in the panel certificates modulo 181. -/
noncomputable def e181x4810 : Entry :=
  ⟨((1980,-1260,1365),(-1260,555,2340),(-1365,-2340,-180)),0,0,146⟩
/-- Rotation entry 4811 in the panel certificates modulo 181. -/
noncomputable def e181x4811 : Entry :=
  ⟨((1260,-2340,-555),(-1365,-180,-2340),(-1980,-1365,1260)),0,0,149⟩
/-- Rotation entry 4812 in the panel certificates modulo 181. -/
noncomputable def e181x4812 : Entry :=
  ⟨((360,-1755,2040),(-2580,360,765),(-765,-2040,-1620)),0,0,161⟩
/-- Rotation entry 4813 in the panel certificates modulo 181. -/
noncomputable def e181x4813 : Entry :=
  ⟨((360,-2580,-765),(-1755,360,-2040),(2040,765,-1620)),0,0,172⟩
/-- Rotation entry 4814 in the panel certificates modulo 181. -/
noncomputable def e181x4814 : Entry :=
  ⟨((-360,-2580,-765),(-2040,765,-1620),(-1755,-360,2040)),0,0,177⟩
/-- Rotation entry 4815 in the panel certificates modulo 181. -/
noncomputable def e181x4815 : Entry :=
  ⟨((-765,-1620,-2040),(-2580,765,360),(-360,-2040,1755)),0,0,179⟩
/-- Rotation entry 4816 in the panel certificates modulo 181. -/
noncomputable def e181x4816 : Entry := ⟨((765,-2040,1620),(2580,360,-765),(360,1755,2040)),0,0,181⟩
/-- Rotation entry 4817 in the panel certificates modulo 181. -/
noncomputable def e181x4817 : Entry :=
  ⟨((-2390,-1255,290),(-590,1610,2105),(-1145,1790,-1690)),4,0,4⟩
/-- Rotation entry 4818 in the panel certificates modulo 181. -/
noncomputable def e181x4818 : Entry :=
  ⟨((-1895,710,-1810),(1090,-1705,-1810),(-1610,-1990,905)),4,0,12⟩
/-- Rotation entry 4819 in the panel certificates modulo 181. -/
noncomputable def e181x4819 : Entry :=
  ⟨((1610,-470,-2135),(-2170,-665,-1490),(265,-2590,770)),4,0,18⟩
/-- Rotation entry 4820 in the panel certificates modulo 181. -/
noncomputable def e181x4820 : Entry :=
  ⟨((-770,-265,-2590),(-2135,1610,470),(-1490,-2170,665)),4,0,28⟩
/-- Rotation entry 4821 in the panel certificates modulo 181. -/
noncomputable def e181x4821 : Entry := ⟨((-2585,-430,710),(670,290,2615),(490,-2665,170)),4,0,34⟩
/-- Rotation entry 4822 in the panel certificates modulo 181. -/
noncomputable def e181x4822 : Entry :=
  ⟨((2105,-1610,-590),(290,1255,-2390),(-1690,-1790,-1145)),4,0,36⟩
/-- Rotation entry 4823 in the panel certificates modulo 181. -/
noncomputable def e181x4823 : Entry :=
  ⟨((410,535,-2630),(1865,-1970,-110),(-1930,-1790,-665)),4,0,38⟩
/-- Rotation entry 4824 in the panel certificates modulo 181. -/
noncomputable def e181x4824 : Entry := ⟨((665,-1490,2170),(-470,2135,1610),(-2590,-770,265)),4,0,40⟩
/-- Rotation entry 4825 in the panel certificates modulo 181. -/
noncomputable def e181x4825 : Entry :=
  ⟨((1810,-1705,-1090),(-905,-1990,1610),(-1810,-710,-1895)),4,0,54⟩
/-- Rotation entry 4826 in the panel certificates modulo 181. -/
noncomputable def e181x4826 : Entry :=
  ⟨((-1790,455,-1990),(-1495,1510,1690),(-1390,-2210,745)),4,0,64⟩
/-- Rotation entry 4827 in the panel certificates modulo 181. -/
noncomputable def e181x4827 : Entry :=
  ⟨((-2615,-730,-10),(-590,2135,-1570),(430,-1510,-2215)),4,0,67⟩
/-- Rotation entry 4828 in the panel certificates modulo 181. -/
noncomputable def e181x4828 : Entry :=
  ⟨((-910,-2375,-950),(950,-1250,2215),(2375,-410,-1250)),4,0,69⟩
/-- Rotation entry 4829 in the panel certificates modulo 181. -/
noncomputable def e181x4829 : Entry := ⟨((950,-2375,910),(2215,1250,950),(1250,-410,-2375)),4,0,71⟩
/-- Rotation entry 4830 in the panel certificates modulo 181. -/
noncomputable def e181x4830 : Entry :=
  ⟨((-535,-1790,-1970),(410,1930,-1865),(2630,-665,-110)),4,0,80⟩
/-- Rotation entry 4831 in the panel certificates modulo 181. -/
noncomputable def e181x4831 : Entry := ⟨((-310,-770,-2585),(-2530,985,10),(935,2410,-830)),4,0,81⟩
/-- Rotation entry 4832 in the panel certificates modulo 181. -/
noncomputable def e181x4832 : Entry := ⟨((-730,-2615,10),(2135,-590,1570),(-1510,430,2215)),4,0,82⟩
/-- Rotation entry 4833 in the panel certificates modulo 181. -/
noncomputable def e181x4833 : Entry :=
  ⟨((-1270,-935,-2210),(935,2110,-1430),(2210,-1430,-665)),4,0,95⟩
/-- Rotation entry 4834 in the panel certificates modulo 181. -/
noncomputable def e181x4834 : Entry :=
  ⟨((-1570,-590,-2135),(-2215,430,1510),(10,2615,-730)),4,0,102⟩
/-- Rotation entry 4835 in the panel certificates modulo 181. -/
noncomputable def e181x4835 : Entry := ⟨((-490,-2585,670),(-2665,430,-290),(-170,710,2615)),4,0,107⟩
/-- Rotation entry 4836 in the panel certificates modulo 181. -/
noncomputable def e181x4836 : Entry := ⟨((-2585,-490,-670),(-710,170,2615),(430,-2665,290)),4,0,108⟩
/-- Rotation entry 4837 in the panel certificates modulo 181. -/
noncomputable def e181x4837 : Entry :=
  ⟨((1790,-215,-2030),(830,-2390,985),(-1865,-1270,-1510)),4,0,115⟩
/-- Rotation entry 4838 in the panel certificates modulo 181. -/
noncomputable def e181x4838 : Entry :=
  ⟨((-2615,710,170),(-290,-430,-2665),(-670,-2585,490)),4,0,117⟩
/-- Rotation entry 4839 in the panel certificates modulo 181. -/
noncomputable def e181x4839 : Entry :=
  ⟨((-265,-1610,2170),(-2590,-470,-665),(770,-2135,-1490)),4,0,123⟩
/-- Rotation entry 4840 in the panel certificates modulo 181. -/
noncomputable def e181x4840 : Entry :=
  ⟨((-1250,-25,-2410),(-535,2650,250),(2350,590,-1225)),4,0,136⟩
/-- Rotation entry 4841 in the panel certificates modulo 181. -/
noncomputable def e181x4841 : Entry :=
  ⟨((-1250,-535,-2350),(-25,2650,-590),(2410,-250,-1225)),4,0,162⟩
/-- Rotation entry 4842 in the panel certificates modulo 181. -/
noncomputable def e181x4842 : Entry :=
  ⟨((-2695,310,-110),(310,2090,-1705),(-110,-1705,-2110)),4,0,163⟩
/-- Rotation entry 4843 in the panel certificates modulo 181. -/
noncomputable def e181x4843 : Entry :=
  ⟨((2215,-1390,-730),(1130,535,2410),(-1090,-2270,1015)),4,0,165⟩
/-- Rotation entry 4844 in the panel certificates modulo 181. -/
noncomputable def e181x4844 : Entry :=
  ⟨((1330,-1735,1610),(-910,1330,2185),(-2185,-1610,70)),4,0,166⟩
/-- Rotation entry 4845 in the panel certificates modulo 181. -/
noncomputable def e181x4845 : Entry :=
  ⟨((910,-2185,-1330),(1330,1610,-1735),(2185,-70,1610)),4,0,169⟩
/-- Rotation entry 4846 in the panel certificates modulo 181. -/
noncomputable def e181x4846 : Entry :=
  ⟨((310,110,-2695),(1705,-2110,110),(-2090,-1705,-310)),4,0,174⟩
/-- Rotation entry 4847 in the panel certificates modulo 181. -/
noncomputable def e181x4847 : Entry :=
  ⟨((-1251,-2160,-1068),(1932,-180,-1899),(-1440,1635,-1620)),0,2,23⟩
/-- Rotation entry 4848 in the panel certificates modulo 181. -/
noncomputable def e181x4848 : Entry :=
  ⟨((-360,-2160,-1605),(1467,1200,-1944),(2256,-1125,1008)),0,2,47⟩
/-- Rotation entry 4849 in the panel certificates modulo 181. -/
noncomputable def e181x4849 : Entry :=
  ⟨((315,-1440,-2280),(2592,795,-144),(-744,2160,-1467)),0,2,60⟩
/-- Rotation entry 4850 in the panel certificates modulo 181. -/
noncomputable def e181x4850 : Entry :=
  ⟨((2205,-960,-1260),(756,-1260,2283),(-1392,-2205,-756)),0,2,86⟩
/-- Rotation entry 4851 in the panel certificates modulo 181. -/
noncomputable def e181x4851 : Entry :=
  ⟨((-2124,-1635,-432),(-660,1440,-2205),(-1557,1620,1524)),0,2,87⟩
/-- Rotation entry 4852 in the panel certificates modulo 181. -/
noncomputable def e181x4852 : Entry :=
  ⟨((-1260,-960,-2205),(-2283,1260,756),(-756,-2205,1392)),0,2,93⟩
/-- Rotation entry 4853 in the panel certificates modulo 181. -/
noncomputable def e181x4853 : Entry :=
  ⟨((-1068,-765,2376),(-2475,660,-900),(-324,-2520,-957)),0,2,105⟩
/-- Rotation entry 4854 in the panel certificates modulo 181. -/
noncomputable def e181x4854 : Entry :=
  ⟨((-2364,-180,1323),(1152,-1635,1836),(-675,-2160,-1500)),0,2,112⟩
/-- Rotation entry 4855 in the panel certificates modulo 181. -/
noncomputable def e181x4855 : Entry := ⟨((324,-2520,957),(2475,660,900),(1068,-765,-2376)),0,2,120⟩
/-- Rotation entry 4856 in the panel certificates modulo 181. -/
noncomputable def e181x4856 : Entry :=
  ⟨((-189,-1980,1848),(1848,1260,1539),(-1980,1365,1260)),0,2,142⟩
/-- Rotation entry 4857 in the panel certificates modulo 181. -/
noncomputable def e181x4857 : Entry :=
  ⟨((-1365,-2340,180),(-2196,1200,-1053),(-828,675,2496)),0,2,148⟩
/-- Rotation entry 4858 in the panel certificates modulo 181. -/
noncomputable def e181x4858 : Entry :=
  ⟨((-1584,-1605,-1512),(-2040,360,1755),(-837,2160,-1416)),0,2,159⟩
/-- Rotation entry 4859 in the panel certificates modulo 181. -/
noncomputable def e181x4859 : Entry :=
  ⟨((-1848,-1755,936),(-1755,2040,360),(-936,-360,-2523)),0,2,173⟩
/-- Rotation entry 4860 in the panel certificates modulo 181. -/
noncomputable def e181x4860 : Entry :=
  ⟨((1440,-795,-2160),(1620,2160,285),(-1635,1440,-1620)),0,0,34⟩
/-- Rotation entry 4861 in the panel certificates modulo 181. -/
noncomputable def e181x4861 : Entry :=
  ⟨((-765,660,-2520),(-2280,-1440,315),(1260,-2205,-960)),0,0,66⟩
/-- Rotation entry 4862 in the panel certificates modulo 181. -/
noncomputable def e181x4862 : Entry :=
  ⟨((1500,-2160,675),(-2160,-1125,1200),(-675,-1200,-2340)),0,0,129⟩
/-- Rotation entry 4863 in the panel certificates modulo 181. -/
noncomputable def e181x4863 : Entry :=
  ⟨((-2160,-1200,-1125),(1500,-675,-2160),(-675,2340,-1200)),0,0,133⟩
/-- Rotation entry 4864 in the panel certificates modulo 181. -/
noncomputable def e181x4864 : Entry :=
  ⟨((-2170,-665,-1490),(1610,-470,-2135),(-265,2590,-770)),4,0,18⟩
/-- Rotation entry 4865 in the panel certificates modulo 181. -/
noncomputable def e181x4865 : Entry :=
  ⟨((-2590,-770,265),(665,-1490,2170),(470,-2135,-1610)),4,0,40⟩
/-- Rotation entry 4866 in the panel certificates modulo 181. -/
noncomputable def e181x4866 : Entry :=
  ⟨((1015,-490,-2470),(-1490,2030,-1015),(-2030,-1735,-490)),4,0,46⟩
/-- Rotation entry 4867 in the panel certificates modulo 181. -/
noncomputable def e181x4867 : Entry :=
  ⟨((430,-2215,-1510),(-590,-1570,2135),(-2615,-10,-730)),4,0,93⟩
/-- Rotation entry 4868 in the panel certificates modulo 181. -/
noncomputable def e181x4868 : Entry :=
  ⟨((-2665,430,-290),(-490,-2585,670),(170,-710,-2615)),4,0,107⟩
/-- Rotation entry 4869 in the panel certificates modulo 181. -/
noncomputable def e181x4869 : Entry :=
  ⟨((-1270,-2390,-215),(1865,-830,-1790),(1510,-985,2030)),4,0,120⟩
/-- Rotation entry 4870 in the panel certificates modulo 181. -/
noncomputable def e181x4870 : Entry := ⟨((25,-2410,1250),(590,1225,2350),(2650,-250,-535)),4,0,152⟩
/-- Rotation entry 4871 in the panel certificates modulo 181. -/
noncomputable def e181x4871 : Entry :=
  ⟨((250,-1225,-2410),(535,-2350,1250),(-2650,-590,25)),4,0,177⟩
/-- Rotation entry 4872 in the panel certificates modulo 181. -/
noncomputable def e181x4872 : Entry :=
  ⟨((-2110,-110,1705),(-1705,310,-2090),(-110,-2695,-310)),4,0,182⟩
/-- Rotation entry 4873 in the panel certificates modulo 181. -/
noncomputable def e181x4873 : Entry :=
  ⟨((-612,1620,-2091),(-2280,765,1260),(-1341,-2040,-1188)),0,2,101⟩
/-- Rotation entry 4874 in the panel certificates modulo 181. -/
noncomputable def e181x4874 : Entry :=
  ⟨((1512,-1605,-1584),(1755,-360,2040),(-1416,-2160,837)),0,2,172⟩
/-- Rotation entry 4875 in the panel certificates modulo 181. -/
noncomputable def e181x4875 : Entry := ⟨((905,-1810,1810),(-362,1810,1991),(-2534,-905,362)),2,3,0⟩
/-- Rotation entry 4876 in the panel certificates modulo 181. -/
noncomputable def e181x4876 : Entry :=
  ⟨((-1991,-362,-1810),(362,2534,-905),(1810,-905,-1810)),2,4,0⟩
/-- Rotation entry 4877 in the panel certificates modulo 181. -/
noncomputable def e181x4877 : Entry := ⟨((960,-1260,-2205),(2520,765,660),(315,-2280,1440)),0,0,61⟩
/-- Rotation entry 4878 in the panel certificates modulo 181. -/
noncomputable def e181x4878 : Entry :=
  ⟨((-665,-1790,-1930),(-2630,535,410),(-110,-1970,1865)),2,0,4⟩
/-- Rotation entry 4879 in the panel certificates modulo 181. -/
noncomputable def e181x4879 : Entry :=
  ⟨((1610,-1990,-905),(-1090,-1705,1810),(-1895,-710,-1810)),2,0,9⟩
/-- Rotation entry 4880 in the panel certificates modulo 181. -/
noncomputable def e181x4880 : Entry :=
  ⟨((-1990,905,-1610),(710,-1810,-1895),(-1705,-1810,1090)),2,0,10⟩
/-- Rotation entry 4881 in the panel certificates modulo 181. -/
noncomputable def e181x4881 : Entry :=
  ⟨((-2425,410,1150),(-1090,425,-2450),(-550,-2650,-215)),2,0,18⟩
/-- Rotation entry 4882 in the panel certificates modulo 181. -/
noncomputable def e181x4882 : Entry :=
  ⟨((-745,-1690,1990),(2210,-1510,-455),(-1390,-1495,-1790)),2,0,23⟩
/-- Rotation entry 4883 in the panel certificates modulo 181. -/
noncomputable def e181x4883 : Entry :=
  ⟨((-2210,-455,-1510),(1390,-1790,-1495),(-745,-1990,1690)),2,0,28⟩
/-- Rotation entry 4884 in the panel certificates modulo 181. -/
noncomputable def e181x4884 : Entry :=
  ⟨((-670,290,-2615),(2585,-430,-710),(-490,-2665,-170)),2,0,40⟩
/-- Rotation entry 4885 in the panel certificates modulo 181. -/
noncomputable def e181x4885 : Entry :=
  ⟨((-1970,-110,1865),(-535,2630,-410),(-1790,-665,-1930)),2,0,46⟩
/-- Rotation entry 4886 in the panel certificates modulo 181. -/
noncomputable def e181x4886 : Entry :=
  ⟨((-905,-1610,-1990),(1810,-1895,710),(1810,1090,-1705)),2,0,54⟩
/-- Rotation entry 4887 in the panel certificates modulo 181. -/
noncomputable def e181x4887 : Entry :=
  ⟨((-1150,215,-2450),(-2425,-550,1090),(410,-2650,-425)),2,0,60⟩
/-- Rotation entry 4888 in the panel certificates modulo 181. -/
noncomputable def e181x4888 : Entry := ⟨((2410,-830,935),(985,10,-2530),(-770,-2585,-310)),2,0,64⟩
/-- Rotation entry 4889 in the panel certificates modulo 181. -/
noncomputable def e181x4889 : Entry :=
  ⟨((535,-1790,1970),(-2630,-665,110),(410,-1930,-1865)),2,0,71⟩
/-- Rotation entry 4890 in the panel certificates modulo 181. -/
noncomputable def e181x4890 : Entry := ⟨((535,-1970,1790),(410,1865,1930),(-2630,-110,665)),2,0,81⟩
/-- Rotation entry 4891 in the panel certificates modulo 181. -/
noncomputable def e181x4891 : Entry :=
  ⟨((-215,-2450,-1150),(2650,-425,410),(550,1090,-2425)),2,0,82⟩
/-- Rotation entry 4892 in the panel certificates modulo 181. -/
noncomputable def e181x4892 : Entry :=
  ⟨((1390,-2210,-745),(1495,1510,-1690),(-1790,-455,-1990)),2,0,87⟩
/-- Rotation entry 4893 in the panel certificates modulo 181. -/
noncomputable def e181x4893 : Entry :=
  ⟨((-1430,-2210,665),(-935,1270,2210),(2110,-935,1430)),2,0,93⟩
/-- Rotation entry 4894 in the panel certificates modulo 181. -/
noncomputable def e181x4894 : Entry :=
  ⟨((-2425,-1090,550),(410,425,2650),(-1150,2450,-215)),2,0,102⟩
/-- Rotation entry 4895 in the panel certificates modulo 181. -/
noncomputable def e181x4895 : Entry :=
  ⟨((-1865,-830,1790),(1270,-2390,215),(-1510,-985,-2030)),2,0,105⟩
/-- Rotation entry 4896 in the panel certificates modulo 181. -/
noncomputable def e181x4896 : Entry :=
  ⟨((-1270,-1510,-1865),(215,2030,-1790),(2390,-985,-830)),2,0,107⟩
/-- Rotation entry 4897 in the panel certificates modulo 181. -/
noncomputable def e181x4897 : Entry :=
  ⟨((2270,-1390,535),(-1015,-730,2410),(-1090,-2215,-1130)),2,0,115⟩
/-- Rotation entry 4898 in the panel certificates modulo 181. -/
noncomputable def e181x4898 : Entry :=
  ⟨((1865,-1510,1270),(-830,985,2390),(-1790,-2030,215)),2,0,117⟩
/-- Rotation entry 4899 in the panel certificates modulo 181. -/
noncomputable def e181x4899 : Entry :=
  ⟨((-1015,-2410,730),(2270,-535,1390),(-1090,1130,2215)),2,0,123⟩
/-- Rotation entry 4900 in the panel certificates modulo 181. -/
noncomputable def e181x4900 : Entry := ⟨((770,-2410,985),(2585,830,10),(-310,935,2530)),2,0,136⟩
/-- Rotation entry 4901 in the panel certificates modulo 181. -/
noncomputable def e181x4901 : Entry :=
  ⟨((-2650,-535,250),(590,-2350,1225),(25,-1250,-2410)),2,0,148⟩
/-- Rotation entry 4902 in the panel certificates modulo 181. -/
noncomputable def e181x4902 : Entry := ⟨((1250,-2350,535),(-25,590,2650),(-2410,-1225,250)),2,0,159⟩
/-- Rotation entry 4903 in the panel certificates modulo 181. -/
noncomputable def e181x4903 : Entry :=
  ⟨((-2185,-70,-1610),(910,2185,-1330),(1330,-1610,-1735)),2,0,162⟩
/-- Rotation entry 4904 in the panel certificates modulo 181. -/
noncomputable def e181x4904 : Entry :=
  ⟨((2270,-1015,1090),(-1390,-730,2215),(-535,-2410,-1130)),2,0,163⟩
/-- Rotation entry 4905 in the panel certificates modulo 181. -/
noncomputable def e181x4905 : Entry :=
  ⟨((1610,-2185,70),(1735,1330,1610),(-1330,-910,2185)),2,0,165⟩
/-- Rotation entry 4906 in the panel certificates modulo 181. -/
noncomputable def e181x4906 : Entry :=
  ⟨((-310,-1705,-2090),(-2695,110,310),(110,-2110,1705)),2,0,166⟩
/-- Rotation entry 4907 in the panel certificates modulo 181. -/
noncomputable def e181x4907 : Entry := ⟨((-2410,-250,1225),(25,2650,590),(-1250,535,-2350)),2,0,169⟩
/-- Rotation entry 4908 in the panel certificates modulo 181. -/
noncomputable def e181x4908 : Entry :=
  ⟨((710,-1895,1810),(-1705,1090,1810),(-1990,-1610,-905)),4,0,9⟩
/-- Rotation entry 4909 in the panel certificates modulo 181. -/
noncomputable def e181x4909 : Entry :=
  ⟨((-1990,-905,-1610),(-1705,1810,1090),(710,1810,-1895)),4,0,10⟩
/-- Rotation entry 4910 in the panel certificates modulo 181. -/
noncomputable def e181x4910 : Entry := ⟨((-2530,985,10),(-310,-770,-2585),(-935,-2410,830)),4,0,81⟩
/-- Rotation entry 4911 in the panel certificates modulo 181. -/
noncomputable def e181x4911 : Entry :=
  ⟨((-215,-1150,2450),(-550,2425,1090),(-2650,-410,-425)),4,0,86⟩
/-- Rotation entry 4912 in the panel certificates modulo 181. -/
noncomputable def e181x4912 : Entry := ⟨((-2700,-285,0),(-171,1620,2172),(-228,2160,-1629)),0,2,12⟩
/-- Rotation entry 4913 in the panel certificates modulo 181. -/
noncomputable def e181x4913 : Entry :=
  ⟨((-444,675,-2592),(-2133,1500,756),(-1620,-2160,-285)),0,2,34⟩
/-- Rotation entry 4914 in the panel certificates modulo 181. -/
noncomputable def e181x4914 : Entry :=
  ⟨((-2520,315,-960),(-1008,-960,2331),(69,-2520,-1008)),0,2,69⟩
/-- Rotation entry 4915 in the panel certificates modulo 181. -/
noncomputable def e181x4915 : Entry :=
  ⟨((-2205,-1440,660),(-1524,1620,-1557),(432,-1635,-2124)),0,2,80⟩
/-- Rotation entry 4916 in the panel certificates modulo 181. -/
noncomputable def e181x4916 : Entry :=
  ⟨((1764,-1365,-1548),(1827,1980,336),(960,-1260,2205)),0,2,95⟩
/-- Rotation entry 4917 in the panel certificates modulo 181. -/
noncomputable def e181x4917 : Entry :=
  ⟨((-1341,-2280,612),(2040,-765,1620),(1188,-1260,-2091)),0,2,177⟩
/-- Rotation entry 4918 in the panel certificates modulo 181. -/
noncomputable def e181x4918 : Entry := ⟨((-228,-171,-2700),(1629,-2172,0),(-2160,-1620,285)),0,4,23⟩
/-- Rotation entry 4919 in the panel certificates modulo 181. -/
noncomputable def e181x4919 : Entry := ⟨((-2685,180,360),(396,747,2580),(-72,-2604,765)),0,4,47⟩
/-- Rotation entry 4920 in the panel certificates modulo 181. -/
noncomputable def e181x4920 : Entry :=
  ⟨((-2520,660,-765),(-828,-171,2580),(-579,-2628,-360)),0,4,60⟩
/-- Rotation entry 4921 in the panel certificates modulo 181. -/
noncomputable def e181x4921 : Entry :=
  ⟨((-765,-2280,-1260),(-2412,1116,-555),(984,963,-2340)),0,4,87⟩
/-- Rotation entry 4922 in the panel certificates modulo 181. -/
noncomputable def e181x4922 : Entry :=
  ⟨((765,-2520,660),(1068,-324,-2475),(-2376,-957,-900)),0,4,93⟩
/-- Rotation entry 4923 in the panel certificates modulo 181. -/
noncomputable def e181x4923 : Entry :=
  ⟨((963,-984,2340),(-2280,765,1260),(-1116,-2412,-555)),0,4,101⟩
/-- Rotation entry 4924 in the panel certificates modulo 181. -/
noncomputable def e181x4924 : Entry :=
  ⟨((-957,-324,-2520),(900,2475,-660),(2376,-1068,-765)),0,4,105⟩
/-- Rotation entry 4925 in the panel certificates modulo 181. -/
noncomputable def e181x4925 : Entry :=
  ⟨((-1200,-1125,2160),(-1467,2256,360),(-1944,-1008,-1605)),0,4,112⟩
/-- Rotation entry 4926 in the panel certificates modulo 181. -/
noncomputable def e181x4926 : Entry :=
  ⟨((1980,-1365,-1260),(1827,1764,960),(336,-1548,2205)),0,4,142⟩
/-- Rotation entry 4927 in the panel certificates modulo 181. -/
noncomputable def e181x4927 : Entry :=
  ⟨((-1260,555,-2340),(2403,396,-1200),(96,-2628,-675)),0,4,148⟩
/-- Rotation entry 4928 in the panel certificates modulo 181. -/
noncomputable def e181x4928 : Entry :=
  ⟨((-765,-2580,-360),(-72,396,-2685),(2604,-747,-180)),0,4,159⟩
/-- Rotation entry 4929 in the panel certificates modulo 181. -/
noncomputable def e181x4929 : Entry := ⟨((-2628,-171,-660),(-360,2580,765),(579,828,-2520)),0,4,172⟩
/-- Rotation entry 4930 in the panel certificates modulo 181. -/
noncomputable def e181x4930 : Entry := ⟨((494,-2665,-158),(2105,290,1690),(-1642,-430,2119)),2,2,67⟩
/-- Rotation entry 4931 in the panel certificates modulo 181. -/
noncomputable def e181x4931 : Entry := ⟨((-1559,-1250,1838),(2062,25,1766),(-830,2410,935)),2,2,101⟩
/-- Rotation entry 4932 in the panel certificates modulo 181. -/
noncomputable def e181x4932 : Entry :=
  ⟨((1620,-1635,1440),(285,-1620,-2160),(-2160,-1440,795)),0,0,15⟩
/-- Rotation entry 4933 in the panel certificates modulo 181. -/
noncomputable def e181x4933 : Entry :=
  ⟨((-2520,-660,765),(-315,-1440,-2280),(960,-2205,1260)),0,0,57⟩
/-- Rotation entry 4934 in the panel certificates modulo 181. -/
noncomputable def e181x4934 : Entry := ⟨((2280,-1440,315),(1260,2205,960),(-765,-660,2520)),0,0,67⟩
/-- Rotation entry 4935 in the panel certificates modulo 181. -/
noncomputable def e181x4935 : Entry :=
  ⟨((-1440,-2280,315),(-660,765,2520),(-2205,1260,-960)),0,0,83⟩
/-- Rotation entry 4936 in the panel certificates modulo 181. -/
noncomputable def e181x4936 : Entry := ⟨((960,-1260,2205),(-315,2280,1440),(-2520,-765,660)),0,0,95⟩
/-- Rotation entry 4937 in the panel certificates modulo 181. -/
noncomputable def e181x4937 : Entry :=
  ⟨((-1260,-2340,555),(-1365,180,-2340),(-1980,1365,1260)),0,0,142⟩
/-- Rotation entry 4938 in the panel certificates modulo 181. -/
noncomputable def e181x4938 : Entry :=
  ⟨((-765,-2040,-1620),(-2580,360,765),(360,-1755,2040)),0,0,161⟩
/-- Rotation entry 4939 in the panel certificates modulo 181. -/
noncomputable def e181x4939 : Entry :=
  ⟨((2040,-360,1755),(1620,-765,-2040),(-765,-2580,360)),0,0,170⟩
/-- Rotation entry 4940 in the panel certificates modulo 181. -/
noncomputable def e181x4940 : Entry :=
  ⟨((-360,-765,2580),(2040,1620,765),(1755,-2040,-360)),0,0,173⟩
/-- Rotation entry 4941 in the panel certificates modulo 181. -/
noncomputable def e181x4941 : Entry :=
  ⟨((360,-765,-2580),(2040,-1620,765),(-1755,-2040,360)),0,0,178⟩
/-- Rotation entry 4942 in the panel certificates modulo 181. -/
noncomputable def e181x4942 : Entry :=
  ⟨((710,-1810,-1895),(-1990,905,-1610),(1705,1810,-1090)),2,0,10⟩
/-- Rotation entry 4943 in the panel certificates modulo 181. -/
noncomputable def e181x4943 : Entry :=
  ⟨((1895,-1810,-710),(1610,905,1990),(-1090,-1810,1705)),2,0,11⟩
/-- Rotation entry 4944 in the panel certificates modulo 181. -/
noncomputable def e181x4944 : Entry :=
  ⟨((1990,-1610,905),(710,1895,1810),(-1705,-1090,1810)),2,0,12⟩
/-- Rotation entry 4945 in the panel certificates modulo 181. -/
noncomputable def e181x4945 : Entry := ⟨((1930,-1790,665),(1865,1970,-110),(-410,535,2630)),2,0,36⟩
/-- Rotation entry 4946 in the panel certificates modulo 181. -/
noncomputable def e181x4946 : Entry :=
  ⟨((-2210,-1430,665),(-935,2110,1430),(1270,-935,2210)),2,0,56⟩
/-- Rotation entry 4947 in the panel certificates modulo 181. -/
noncomputable def e181x4947 : Entry :=
  ⟨((455,-1990,-1790),(2210,-745,1390),(1510,1690,-1495)),2,0,59⟩
/-- Rotation entry 4948 in the panel certificates modulo 181. -/
noncomputable def e181x4948 : Entry := ⟨((590,-1570,-2135),(430,2215,-1510),(2615,-10,730)),2,0,70⟩
/-- Rotation entry 4949 in the panel certificates modulo 181. -/
noncomputable def e181x4949 : Entry := ⟨((-935,-830,-2410),(-310,2585,-770),(2530,10,-985)),2,0,85⟩
/-- Rotation entry 4950 in the panel certificates modulo 181. -/
noncomputable def e181x4950 : Entry :=
  ⟨((-1790,-455,-1990),(1390,-2210,-745),(-1495,-1510,1690)),2,0,87⟩
/-- Rotation entry 4951 in the panel certificates modulo 181. -/
noncomputable def e181x4951 : Entry :=
  ⟨((-2135,-1490,770),(-470,-665,-2590),(-1610,2170,-265)),2,0,108⟩
/-- Rotation entry 4952 in the panel certificates modulo 181. -/
noncomputable def e181x4952 : Entry := ⟨((-2470,-910,-665),(-910,665,2470),(665,-2470,910)),2,0,121⟩
/-- Rotation entry 4953 in the panel certificates modulo 181. -/
noncomputable def e181x4953 : Entry := ⟨((-171,-1620,2172),(228,2160,1629),(2700,-285,0)),0,2,9⟩
/-- Rotation entry 4954 in the panel certificates modulo 181. -/
noncomputable def e181x4954 : Entry :=
  ⟨((-1620,-2160,-285),(444,-675,2592),(-2133,1500,756)),0,2,34⟩
/-- Rotation entry 4955 in the panel certificates modulo 181. -/
noncomputable def e181x4955 : Entry := ⟨((0,-285,2700),(-1629,2160,228),(-2172,-1620,-171)),0,2,54⟩
/-- Rotation entry 4956 in the panel certificates modulo 181. -/
noncomputable def e181x4956 : Entry :=
  ⟨((-1200,-2340,-675),(2196,-1365,828),(1053,180,-2496)),0,2,116⟩
/-- Rotation entry 4957 in the panel certificates modulo 181. -/
noncomputable def e181x4957 : Entry :=
  ⟨((-2590,265,-770),(-665,-2170,1490),(470,-1610,-2135)),4,0,42⟩
/-- Rotation entry 4958 in the panel certificates modulo 181. -/
noncomputable def e181x4958 : Entry := ⟨((-730,10,-2615),(2135,1570,-590),(1510,-2215,-430)),4,0,72⟩
/-- Rotation entry 4959 in the panel certificates modulo 181. -/
noncomputable def e181x4959 : Entry :=
  ⟨((-1610,-1255,1790),(2105,-290,1690),(590,-2390,-1145)),4,0,92⟩
/-- Rotation entry 4960 in the panel certificates modulo 181. -/
noncomputable def e181x4960 : Entry :=
  ⟨((-2170,-1610,265),(-665,470,-2590),(-1490,2135,770)),4,0,114⟩
/-- Rotation entry 4961 in the panel certificates modulo 181. -/
noncomputable def e181x4961 : Entry := ⟨((-935,-310,-2530),(-830,2585,-10),(2410,770,-985)),4,0,146⟩
/-- Rotation entry 4962 in the panel certificates modulo 181. -/
noncomputable def e181x4962 : Entry :=
  ⟨((-1130,-2410,-535),(1090,-1015,2270),(2215,-730,-1390)),4,0,180⟩
/-- Rotation entry 4963 in the panel certificates modulo 181. -/
noncomputable def e181x4963 : Entry := ⟨((-660,-2520,765),(2628,-579,360),(171,-828,-2580)),0,4,86⟩
/-- Rotation entry 4964 in the panel certificates modulo 181. -/
noncomputable def e181x4964 : Entry :=
  ⟨((-2196,828,1365),(1200,-675,2340),(-1053,-2496,-180)),0,4,115⟩
/-- Rotation entry 4965 in the panel certificates modulo 181. -/
noncomputable def e181x4965 : Entry :=
  ⟨((336,-1548,2205),(1980,-1365,-1260),(-1827,-1764,-960)),0,4,142⟩
/-- Rotation entry 4966 in the panel certificates modulo 181. -/
noncomputable def e181x4966 : Entry :=
  ⟨((1755,-2040,-360),(1512,1584,-1605),(-1416,-837,-2160)),0,4,173⟩
/-- Rotation entry 4967 in the panel certificates modulo 181. -/
noncomputable def e181x4967 : Entry := ⟨((171,-2628,-660),(2580,360,-765),(-828,579,-2520)),0,4,181⟩
/-- Rotation entry 4968 in the panel certificates modulo 181. -/
noncomputable def e181x4968 : Entry := ⟨((-360,-2685,180),(1605,-360,-2160),(2160,-180,1635)),0,0,6⟩
/-- Rotation entry 4969 in the panel certificates modulo 181. -/
noncomputable def e181x4969 : Entry := ⟨((0,0,2715),(2700,285,0),(285,-2700,0)),0,0,12⟩
/-- Rotation entry 4970 in the panel certificates modulo 181. -/
noncomputable def e181x4970 : Entry := ⟨((960,-315,2520),(-1260,2280,765),(-2205,-1440,660)),0,0,80⟩
/-- Rotation entry 4971 in the panel certificates modulo 181. -/
noncomputable def e181x4971 : Entry :=
  ⟨((-660,-1440,2205),(-2520,-315,-960),(765,-2280,-1260)),0,0,94⟩
/-- Rotation entry 4972 in the panel certificates modulo 181. -/
noncomputable def e181x4972 : Entry :=
  ⟨((-180,-2340,1365),(-1365,1260,1980),(-2340,-555,-1260)),0,0,154⟩
/-- Rotation entry 4973 in the panel certificates modulo 181. -/
noncomputable def e181x4973 : Entry := ⟨((-765,-360,2580),(1620,2040,765),(2040,-1755,360)),0,0,162⟩
/-- Rotation entry 4974 in the panel certificates modulo 181. -/
noncomputable def e181x4974 : Entry := ⟨((-2630,-410,-535),(110,1865,-1970),(-665,1930,1790)),2,0,2⟩
/-- Rotation entry 4975 in the panel certificates modulo 181. -/
noncomputable def e181x4975 : Entry :=
  ⟨((1735,-2030,-490),(-490,-1015,2470),(-2030,-1490,-1015)),2,0,5⟩
/-- Rotation entry 4976 in the panel certificates modulo 181. -/
noncomputable def e181x4976 : Entry :=
  ⟨((-2105,-1610,590),(290,-1255,-2390),(-1690,1790,-1145)),2,0,38⟩
/-- Rotation entry 4977 in the panel certificates modulo 181. -/
noncomputable def e181x4977 : Entry :=
  ⟨((-1015,-2470,490),(1490,-1015,-2030),(2030,-490,1735)),2,0,47⟩
/-- Rotation entry 4978 in the panel certificates modulo 181. -/
noncomputable def e181x4978 : Entry :=
  ⟨((1810,-1895,710),(-905,-1610,-1990),(-1810,-1090,1705)),2,0,54⟩
/-- Rotation entry 4979 in the panel certificates modulo 181. -/
noncomputable def e181x4979 : Entry :=
  ⟨((455,-1990,-1790),(1510,1690,-1495),(2210,-745,1390)),2,0,59⟩
/-- Rotation entry 4980 in the panel certificates modulo 181. -/
noncomputable def e181x4980 : Entry :=
  ⟨((410,-2650,-425),(-1150,215,-2450),(2425,550,-1090)),2,0,60⟩
/-- Rotation entry 4981 in the panel certificates modulo 181. -/
noncomputable def e181x4981 : Entry :=
  ⟨((-1510,-1495,1690),(2210,-1390,745),(455,1790,1990)),2,0,96⟩
/-- Rotation entry 4982 in the panel certificates modulo 181. -/
noncomputable def e181x4982 : Entry := ⟨((1250,-25,2410),(-2350,590,1225),(-535,-2650,250)),2,0,155⟩
/-- Rotation entry 4983 in the panel certificates modulo 181. -/
noncomputable def e181x4983 : Entry :=
  ⟨((1188,-2040,-1341),(2091,1620,-612),(-1260,765,-2280)),0,2,84⟩
/-- Rotation entry 4984 in the panel certificates modulo 181. -/
noncomputable def e181x4984 : Entry := ⟨((1008,-2520,69),(2331,960,1008),(960,315,-2520)),0,2,85⟩
/-- Rotation entry 4985 in the panel certificates modulo 181. -/
noncomputable def e181x4985 : Entry :=
  ⟨((-963,-2340,-984),(2280,-1260,765),(1116,555,-2412)),0,2,97⟩
/-- Rotation entry 4986 in the panel certificates modulo 181. -/
noncomputable def e181x4986 : Entry :=
  ⟨((-2376,765,-1068),(900,-660,-2475),(-957,-2520,324)),0,2,103⟩
/-- Rotation entry 4987 in the panel certificates modulo 181. -/
noncomputable def e181x4987 : Entry :=
  ⟨((1200,-2160,-1125),(1467,-360,2256),(-1944,-1605,1008)),0,2,113⟩
/-- Rotation entry 4988 in the panel certificates modulo 181. -/
noncomputable def e181x4988 : Entry := ⟨((228,-1629,2160),(171,2172,1620),(2700,0,-285)),0,4,10⟩
/-- Rotation entry 4989 in the panel certificates modulo 181. -/
noncomputable def e181x4989 : Entry :=
  ⟨((-549,-1368,-2280),(1368,1851,-1440),(2280,-1440,315)),0,4,67⟩
/-- Rotation entry 4990 in the panel certificates modulo 181. -/
noncomputable def e181x4990 : Entry := ⟨((-765,-2280,1260),(984,963,2340),(2412,-1116,-555)),0,4,69⟩
/-- Rotation entry 4991 in the panel certificates modulo 181. -/
noncomputable def e181x4991 : Entry :=
  ⟨((-2280,315,1440),(-1467,-744,-2160),(144,-2592,795)),0,4,70⟩
/-- Rotation entry 4992 in the panel certificates modulo 181. -/
noncomputable def e181x4992 : Entry :=
  ⟨((-2331,1008,-960),(-1008,69,2520),(-960,-2520,-315)),0,4,84⟩
/-- Rotation entry 4993 in the panel certificates modulo 181. -/
noncomputable def e181x4993 : Entry :=
  ⟨((12,-1116,-2475),(-2205,1440,-660),(-1584,-2013,900)),0,4,85⟩
/-- Rotation entry 4994 in the panel certificates modulo 181. -/
noncomputable def e181x4994 : Entry :=
  ⟨((-1440,-2205,660),(-1116,-12,-2475),(-2013,1584,900)),0,4,97⟩
/-- Rotation entry 4995 in the panel certificates modulo 181. -/
noncomputable def e181x4995 : Entry :=
  ⟨((-2475,-900,-660),(-1116,2013,1440),(-12,-1584,2205)),0,4,103⟩
/-- Rotation entry 4996 in the panel certificates modulo 181. -/
noncomputable def e181x4996 : Entry := ⟨((-900,-2475,660),(-2376,1068,765),(957,324,2520)),0,4,105⟩
/-- Rotation entry 4997 in the panel certificates modulo 181. -/
noncomputable def e181x4997 : Entry :=
  ⟨((-675,-1500,2160),(-2592,756,-285),(-444,-2133,-1620)),0,4,113⟩
/-- Rotation entry 4998 in the panel certificates modulo 181. -/
noncomputable def e181x4998 : Entry :=
  ⟨((-2256,-1467,360),(-1125,1200,-2160),(1008,-1944,-1605)),0,4,116⟩
/-- Rotation entry 4999 in the panel certificates modulo 181. -/
noncomputable def e181x4999 : Entry :=
  ⟨((96,-2628,-675),(2403,396,-1200),(-1260,555,-2340)),0,4,148⟩

end Sun273568.Panels

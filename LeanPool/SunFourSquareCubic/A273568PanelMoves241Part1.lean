/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Panels

/-! # Rotation certificate entries -/

@[expose] public section

namespace Sun273568.Panels

/-- Rotation entry 2600 in the panel certificates modulo 241. -/
noncomputable def e241x2600 : Entry := ⟨((135,720,3540),(-1920,3015,-540),(3060,1860,-495)),0,0,176⟩
/-- Rotation entry 2601 in the panel certificates modulo 241. -/
noncomputable def e241x2601 : Entry :=
  ⟨((135,3540,-720),(3060,-495,-1860),(-1920,-540,-3015)),0,0,177⟩
/-- Rotation entry 2602 in the panel certificates modulo 241. -/
noncomputable def e241x2602 : Entry :=
  ⟨((2340,2745,240),(2385,-1860,-1980),(-1380,1440,-3015)),0,0,179⟩
/-- Rotation entry 2603 in the panel certificates modulo 241. -/
noncomputable def e241x2603 : Entry :=
  ⟨((1980,3015,240),(-1860,1440,-2745),(-2385,1380,2340)),0,0,181⟩
/-- Rotation entry 2604 in the panel certificates modulo 241. -/
noncomputable def e241x2604 : Entry :=
  ⟨((1380,3015,1440),(2340,240,-2745),(-2385,1980,-1860)),0,0,182⟩
/-- Rotation entry 2605 in the panel certificates modulo 241. -/
noncomputable def e241x2605 : Entry :=
  ⟨((-1380,3015,1440),(-2340,240,-2745),(2385,1980,-1860)),0,0,183⟩
/-- Rotation entry 2606 in the panel certificates modulo 241. -/
noncomputable def e241x2606 : Entry :=
  ⟨((-135,2700,2400),(300,-2385,2700),(-3600,-300,135)),0,0,189⟩
/-- Rotation entry 2607 in the panel certificates modulo 241. -/
noncomputable def e241x2607 : Entry :=
  ⟨((-135,-300,3600),(2400,-2700,-135),(-2700,-2385,-300)),0,0,191⟩
/-- Rotation entry 2608 in the panel certificates modulo 241. -/
noncomputable def e241x2608 : Entry := ⟨((135,2700,2400),(-300,-2385,2700),(3600,-300,135)),0,0,192⟩
/-- Rotation entry 2609 in the panel certificates modulo 241. -/
noncomputable def e241x2609 : Entry :=
  ⟨((300,-135,3600),(2385,-2700,-300),(2700,2400,-135)),0,0,195⟩
/-- Rotation entry 2610 in the panel certificates modulo 241. -/
noncomputable def e241x2610 : Entry := ⟨((-2700,135,2400),(-2385,300,-2700),(300,3600,135)),0,0,196⟩
/-- Rotation entry 2611 in the panel certificates modulo 241. -/
noncomputable def e241x2611 : Entry := ⟨((2700,135,2400),(2385,300,-2700),(-300,3600,135)),0,0,197⟩
/-- Rotation entry 2612 in the panel certificates modulo 241. -/
noncomputable def e241x2612 : Entry :=
  ⟨((-300,-135,3600),(-2385,-2700,-300),(-2700,2400,-135)),0,0,198⟩
/-- Rotation entry 2613 in the panel certificates modulo 241. -/
noncomputable def e241x2613 : Entry :=
  ⟨((-300,3600,-135),(-2385,-300,-2700),(-2700,-135,2400)),0,0,199⟩
/-- Rotation entry 2614 in the panel certificates modulo 241. -/
noncomputable def e241x2614 : Entry := ⟨((-2700,2400,135),(-2385,-2700,300),(300,135,3600)),0,0,200⟩
/-- Rotation entry 2615 in the panel certificates modulo 241. -/
noncomputable def e241x2615 : Entry := ⟨((2700,2400,135),(2385,-2700,300),(-300,135,3600)),0,0,201⟩
/-- Rotation entry 2616 in the panel certificates modulo 241. -/
noncomputable def e241x2616 : Entry :=
  ⟨((300,3600,-135),(2385,-300,-2700),(2700,-135,2400)),0,0,202⟩
/-- Rotation entry 2617 in the panel certificates modulo 241. -/
noncomputable def e241x2617 : Entry := ⟨((135,2400,2700),(-300,2700,-2385),(3600,135,-300)),0,0,203⟩
/-- Rotation entry 2618 in the panel certificates modulo 241. -/
noncomputable def e241x2618 : Entry :=
  ⟨((-135,3600,-300),(2400,-135,-2700),(-2700,-300,-2385)),0,0,209⟩
/-- Rotation entry 2619 in the panel certificates modulo 241. -/
noncomputable def e241x2619 : Entry :=
  ⟨((-135,2400,2700),(300,2700,-2385),(-3600,135,-300)),0,0,210⟩
/-- Rotation entry 2620 in the panel certificates modulo 241. -/
noncomputable def e241x2620 : Entry :=
  ⟨((-1260,2880,1785),(-3060,-1785,720),(1455,-1260,3060)),0,0,213⟩
/-- Rotation entry 2621 in the panel certificates modulo 241. -/
noncomputable def e241x2621 : Entry :=
  ⟨((-1455,3060,1260),(-1260,-1785,2880),(3060,720,1785)),0,0,214⟩
/-- Rotation entry 2622 in the panel certificates modulo 241. -/
noncomputable def e241x2622 : Entry :=
  ⟨((3060,1455,-1260),(720,-3060,-1785),(-1785,1260,-2880)),0,0,216⟩
/-- Rotation entry 2623 in the panel certificates modulo 241. -/
noncomputable def e241x2623 : Entry :=
  ⟨((-1785,2880,1260),(-720,-1785,3060),(3060,1260,1455)),0,0,217⟩
/-- Rotation entry 2624 in the panel certificates modulo 241. -/
noncomputable def e241x2624 : Entry :=
  ⟨((1260,3060,-1455),(-1785,-720,-3060),(2880,-1785,-1260)),0,0,218⟩
/-- Rotation entry 2625 in the panel certificates modulo 241. -/
noncomputable def e241x2625 : Entry :=
  ⟨((3060,-1260,-1455),(-720,1785,-3060),(1785,2880,1260)),0,0,220⟩
/-- Rotation entry 2626 in the panel certificates modulo 241. -/
noncomputable def e241x2626 : Entry :=
  ⟨((1785,3060,-720),(1260,-1455,-3060),(2880,-1260,1785)),0,0,222⟩
/-- Rotation entry 2627 in the panel certificates modulo 241. -/
noncomputable def e241x2627 : Entry :=
  ⟨((1785,-720,3060),(1260,-3060,-1455),(2880,1785,-1260)),0,0,225⟩
/-- Rotation entry 2628 in the panel certificates modulo 241. -/
noncomputable def e241x2628 : Entry :=
  ⟨((3060,-1260,1455),(720,-1785,-3060),(-1785,-2880,1260)),0,0,226⟩
/-- Rotation entry 2629 in the panel certificates modulo 241. -/
noncomputable def e241x2629 : Entry :=
  ⟨((-1785,1260,2880),(-720,3060,-1785),(3060,1455,1260)),0,0,230⟩
/-- Rotation entry 2630 in the panel certificates modulo 241. -/
noncomputable def e241x2630 : Entry :=
  ⟨((-1455,1260,3060),(-1260,2880,-1785),(3060,1785,720)),0,0,231⟩
/-- Rotation entry 2631 in the panel certificates modulo 241. -/
noncomputable def e241x2631 : Entry :=
  ⟨((-1260,1785,2880),(-3060,720,-1785),(1455,3060,-1260)),0,0,233⟩
/-- Rotation entry 2632 in the panel certificates modulo 241. -/
noncomputable def e241x2632 : Entry := ⟨((-225,3600,240),(-240,225,-3600),(-3600,-240,225)),0,0,235⟩
/-- Rotation entry 2633 in the panel certificates modulo 241. -/
noncomputable def e241x2633 : Entry := ⟨((-240,3600,225),(225,240,-3600),(-3600,-225,-240)),0,0,237⟩
/-- Rotation entry 2634 in the panel certificates modulo 241. -/
noncomputable def e241x2634 : Entry := ⟨((225,3600,240),(240,225,-3600),(3600,-240,225)),0,0,238⟩
/-- Rotation entry 2635 in the panel certificates modulo 241. -/
noncomputable def e241x2635 : Entry := ⟨((225,240,3600),(240,-3600,225),(3600,225,-240)),0,0,239⟩
/-- Rotation entry 2636 in the panel certificates modulo 241. -/
noncomputable def e241x2636 : Entry := ⟨((240,225,3600),(-225,-3600,240),(3600,-240,-225)),0,0,240⟩
/-- Rotation entry 2637 in the panel certificates modulo 241. -/
noncomputable def e241x2637 : Entry := ⟨((-240,225,3600),(225,-3600,240),(-3600,-240,-225)),0,0,241⟩
/-- Rotation entry 2638 in the panel certificates modulo 241. -/
noncomputable def e241x2638 : Entry := ⟨((-225,240,3600),(-240,-3600,225),(-3600,225,-240)),0,0,242⟩
/-- Rotation entry 2639 in the panel certificates modulo 241. -/
noncomputable def e241x2639 : Entry := ⟨((190,-5,3610),(-3605,190,190),(190,3610,-5)),1,0,13⟩
/-- Rotation entry 2640 in the panel certificates modulo 241. -/
noncomputable def e241x2640 : Entry :=
  ⟨((3310,805,1210),(-1010,-890,3355),(1045,-3410,-590)),1,0,30⟩
/-- Rotation entry 2641 in the panel certificates modulo 241. -/
noncomputable def e241x2641 : Entry := ⟨((-1010,3355,-890),(3310,1210,805),(-1045,590,3410)),1,0,32⟩
/-- Rotation entry 2642 in the panel certificates modulo 241. -/
noncomputable def e241x2642 : Entry := ⟨((3610,190,-5),(-5,190,3610),(-190,3605,-190)),1,0,35⟩
/-- Rotation entry 2643 in the panel certificates modulo 241. -/
noncomputable def e241x2643 : Entry :=
  ⟨((1435,3310,-230),(2890,-1370,-1685),(1630,-485,3190)),1,0,36⟩
/-- Rotation entry 2644 in the panel certificates modulo 241. -/
noncomputable def e241x2644 : Entry := ⟨((3610,-5,190),(-5,3610,190),(-190,-190,3605)),1,0,37⟩
/-- Rotation entry 2645 in the panel certificates modulo 241. -/
noncomputable def e241x2645 : Entry :=
  ⟨((1435,-230,3310),(2890,-1685,-1370),(1630,3190,-485)),1,0,43⟩
/-- Rotation entry 2646 in the panel certificates modulo 241. -/
noncomputable def e241x2646 : Entry :=
  ⟨((805,1210,3310),(-3410,-590,1045),(-890,3355,-1010)),1,0,50⟩
/-- Rotation entry 2647 in the panel certificates modulo 241. -/
noncomputable def e241x2647 : Entry :=
  ⟨((805,3310,1210),(-3410,1045,-590),(-890,-1010,3355)),1,0,53⟩
/-- Rotation entry 2648 in the panel certificates modulo 241. -/
noncomputable def e241x2648 : Entry := ⟨((85,3610,-170),(-2170,-85,-2890),(2890,-170,-2165)),1,0,58⟩
/-- Rotation entry 2649 in the panel certificates modulo 241. -/
noncomputable def e241x2649 : Entry := ⟨((85,-170,3610),(-2170,-2890,-85),(2890,-2165,-170)),1,0,61⟩
/-- Rotation entry 2650 in the panel certificates modulo 241. -/
noncomputable def e241x2650 : Entry := ⟨((3355,-590,1210),(-1010,1045,3310),(890,3410,-805)),1,0,70⟩
/-- Rotation entry 2651 in the panel certificates modulo 241. -/
noncomputable def e241x2651 : Entry := ⟨((875,2510,2450),(-3490,875,350),(350,2450,-2635)),1,0,71⟩
/-- Rotation entry 2652 in the panel certificates modulo 241. -/
noncomputable def e241x2652 : Entry := ⟨((2885,2030,-790),(-1930,2990,635),(1010,-85,3470)),1,0,80⟩
/-- Rotation entry 2653 in the panel certificates modulo 241. -/
noncomputable def e241x2653 : Entry := ⟨((-1570,3110,965),(1835,1730,-2590),(2690,635,2330)),1,0,85⟩
/-- Rotation entry 2654 in the panel certificates modulo 241. -/
noncomputable def e241x2654 : Entry :=
  ⟨((2630,-1210,2165),(-2315,-2330,1510),(-890,2485,2470)),1,0,99⟩
/-- Rotation entry 2655 in the panel certificates modulo 241. -/
noncomputable def e241x2655 : Entry :=
  ⟨((2590,2485,430),(2170,-2510,1435),(1285,-770,-3290)),1,0,106⟩
/-- Rotation entry 2656 in the panel certificates modulo 241. -/
noncomputable def e241x2656 : Entry :=
  ⟨((-910,2390,2555),(245,-2590,2510),(-3490,-805,-490)),1,0,113⟩
/-- Rotation entry 2657 in the panel certificates modulo 241. -/
noncomputable def e241x2657 : Entry :=
  ⟨((-2290,2795,110),(-2645,-2210,1090),(910,610,3445)),1,0,114⟩
/-- Rotation entry 2658 in the panel certificates modulo 241. -/
noncomputable def e241x2658 : Entry :=
  ⟨((-2885,190,2170),(1570,-2315,2290),(1510,2770,1765)),1,0,118⟩
/-- Rotation entry 2659 in the panel certificates modulo 241. -/
noncomputable def e241x2659 : Entry :=
  ⟨((3010,1870,715),(1870,-2165,-2210),(715,-2210,2770)),1,0,121⟩
/-- Rotation entry 2660 in the panel certificates modulo 241. -/
noncomputable def e241x2660 : Entry :=
  ⟨((-1510,2315,2330),(2470,-890,2485),(2165,2630,-1210)),1,0,129⟩
/-- Rotation entry 2661 in the panel certificates modulo 241. -/
noncomputable def e241x2661 : Entry :=
  ⟨((-1510,2330,2315),(-2470,-2485,890),(2165,-1210,2630)),1,0,131⟩
/-- Rotation entry 2662 in the panel certificates modulo 241. -/
noncomputable def e241x2662 : Entry :=
  ⟨((-2885,2170,190),(1570,2290,-2315),(1510,1765,2770)),1,0,136⟩
/-- Rotation entry 2663 in the panel certificates modulo 241. -/
noncomputable def e241x2663 : Entry :=
  ⟨((-2290,110,2795),(-2645,1090,-2210),(910,3445,610)),1,0,140⟩
/-- Rotation entry 2664 in the panel certificates modulo 241. -/
noncomputable def e241x2664 : Entry :=
  ⟨((-910,2555,2390),(245,2510,-2590),(-3490,-490,-805)),1,0,146⟩
/-- Rotation entry 2665 in the panel certificates modulo 241. -/
noncomputable def e241x2665 : Entry :=
  ⟨((3010,715,1870),(1870,-2210,-2165),(715,2770,-2210)),1,0,147⟩
/-- Rotation entry 2666 in the panel certificates modulo 241. -/
noncomputable def e241x2666 : Entry :=
  ⟨((2590,430,2485),(2170,1435,-2510),(1285,-3290,-770)),1,0,152⟩
/-- Rotation entry 2667 in the panel certificates modulo 241. -/
noncomputable def e241x2667 : Entry := ⟨((2885,-790,2030),(-1930,635,2990),(1010,3470,-85)),1,0,162⟩
/-- Rotation entry 2668 in the panel certificates modulo 241. -/
noncomputable def e241x2668 : Entry :=
  ⟨((-1570,965,3110),(1835,-2590,1730),(2690,2330,635)),1,0,178⟩
/-- Rotation entry 2669 in the panel certificates modulo 241. -/
noncomputable def e241x2669 : Entry :=
  ⟨((3355,1210,-590),(-1010,3310,1045),(890,-805,3410)),1,0,180⟩
/-- Rotation entry 2670 in the panel certificates modulo 241. -/
noncomputable def e241x2670 : Entry := ⟨((875,2450,2510),(-3490,350,875),(350,-2635,2450)),1,0,185⟩
/-- Rotation entry 2671 in the panel certificates modulo 241. -/
noncomputable def e241x2671 : Entry :=
  ⟨((-245,910,3490),(-2510,-2555,490),(2590,-2390,805)),1,0,187⟩
/-- Rotation entry 2672 in the panel certificates modulo 241. -/
noncomputable def e241x2672 : Entry :=
  ⟨((-2245,2690,890),(-1490,-155,-3290),(2410,2410,-1205)),1,0,188⟩
/-- Rotation entry 2673 in the panel certificates modulo 241. -/
noncomputable def e241x2673 : Entry :=
  ⟨((-610,2210,2795),(-910,2645,-2290),(-3445,-1090,110)),1,0,194⟩
/-- Rotation entry 2674 in the panel certificates modulo 241. -/
noncomputable def e241x2674 : Entry :=
  ⟨((-610,2795,2210),(-910,-2290,2645),(-3445,110,-1090)),1,0,205⟩
/-- Rotation entry 2675 in the panel certificates modulo 241. -/
noncomputable def e241x2675 : Entry :=
  ⟨((-2245,890,2690),(-1490,-3290,-155),(2410,-1205,2410)),1,0,206⟩
/-- Rotation entry 2676 in the panel certificates modulo 241. -/
noncomputable def e241x2676 : Entry :=
  ⟨((-245,3490,910),(-2510,490,-2555),(2590,805,-2390)),1,0,208⟩
/-- Rotation entry 2677 in the panel certificates modulo 241. -/
noncomputable def e241x2677 : Entry := ⟨((890,485,3470),(3430,610,-965),(715,-3530,310)),1,0,212⟩
/-- Rotation entry 2678 in the panel certificates modulo 241. -/
noncomputable def e241x2678 : Entry := ⟨((485,3470,890),(-610,965,-3430),(3530,-310,-715)),1,0,219⟩
/-- Rotation entry 2679 in the panel certificates modulo 241. -/
noncomputable def e241x2679 : Entry := ⟨((485,890,3470),(-610,-3430,965),(3530,-715,-310)),1,0,229⟩
/-- Rotation entry 2680 in the panel certificates modulo 241. -/
noncomputable def e241x2680 : Entry := ⟨((890,3470,485),(3430,-965,610),(715,310,-3530)),1,0,232⟩
/-- Rotation entry 2681 in the panel certificates modulo 241. -/
noncomputable def e241x2681 : Entry := ⟨((1080,-1881,2892),(-3135,-1800,0),(-1440,2508,2169)),0,5,1⟩
/-- Rotation entry 2682 in the panel certificates modulo 241. -/
noncomputable def e241x2682 : Entry := ⟨((-1080,2892,1881),(-3135,0,-1800),(1440,2169,-2508)),0,5,2⟩
/-- Rotation entry 2683 in the panel certificates modulo 241. -/
noncomputable def e241x2683 : Entry := ⟨((300,3537,-684),(-3375,516,1188),(-1260,-540,-3345)),0,5,6⟩
/-- Rotation entry 2684 in the panel certificates modulo 241. -/
noncomputable def e241x2684 : Entry :=
  ⟨((2520,2352,-1089),(-2265,1260,-2520),(1260,-2439,-2352)),0,5,9⟩
/-- Rotation entry 2685 in the panel certificates modulo 241. -/
noncomputable def e241x2685 : Entry :=
  ⟨((2745,2268,624),(2340,-2535,-1080),(240,-1224,3393)),0,5,14⟩
/-- Rotation entry 2686 in the panel certificates modulo 241. -/
noncomputable def e241x2686 : Entry :=
  ⟨((2745,-2268,-624),(-240,-1224,3393),(2340,2535,1080)),0,5,15⟩
/-- Rotation entry 2687 in the panel certificates modulo 241. -/
noncomputable def e241x2687 : Entry :=
  ⟨((240,3393,1224),(2745,624,-2268),(-2340,1080,-2535)),0,5,16⟩
/-- Rotation entry 2688 in the panel certificates modulo 241. -/
noncomputable def e241x2688 : Entry :=
  ⟨((2400,1512,2241),(-2700,1191,2088),(135,-3060,1920)),0,5,89⟩
/-- Rotation entry 2689 in the panel certificates modulo 241. -/
noncomputable def e241x2689 : Entry :=
  ⟨((3015,1440,-1380),(1380,-3312,-441),(1440,159,3312)),0,5,142⟩
/-- Rotation entry 2690 in the panel certificates modulo 241. -/
noncomputable def e241x2690 : Entry :=
  ⟨((2340,1380,-2385),(1455,-3276,-468),(2340,657,2676)),0,5,155⟩
/-- Rotation entry 2691 in the panel certificates modulo 241. -/
noncomputable def e241x2691 : Entry :=
  ⟨((-495,3564,-348),(-3540,-540,-495),(-540,273,3564)),0,5,175⟩
/-- Rotation entry 2692 in the panel certificates modulo 241. -/
noncomputable def e241x2692 : Entry :=
  ⟨((-720,408,3519),(1785,-3060,720),(-3060,-1881,-408)),0,5,215⟩
/-- Rotation entry 2693 in the panel certificates modulo 241. -/
noncomputable def e241x2693 : Entry :=
  ⟨((-495,1692,3156),(-1860,-2844,1233),(-3060,1455,-1260)),0,5,221⟩
/-- Rotation entry 2694 in the panel certificates modulo 241. -/
noncomputable def e241x2694 : Entry :=
  ⟨((-1785,2880,-1260),(-1260,672,3321),(2880,2079,672)),0,5,227⟩
/-- Rotation entry 2695 in the panel certificates modulo 241. -/
noncomputable def e241x2695 : Entry :=
  ⟨((-3375,996,828),(-300,1647,-3204),(1260,3060,1455)),0,5,228⟩
/-- Rotation entry 2696 in the panel certificates modulo 241. -/
noncomputable def e241x2696 : Entry :=
  ⟨((-2315,2290,1570),(-1510,677,-3214),(2330,2714,-523)),1,5,109⟩
/-- Rotation entry 2697 in the panel certificates modulo 241. -/
noncomputable def e241x2697 : Entry :=
  ⟨((2340,2340,1455),(1080,-2535,2340),(-2535,1080,2340)),0,0,37⟩
/-- Rotation entry 2698 in the panel certificates modulo 241. -/
noncomputable def e241x2698 : Entry :=
  ⟨((3000,1575,1260),(-1260,-300,3375),(1575,-3240,300)),0,0,99⟩
/-- Rotation entry 2699 in the panel certificates modulo 241. -/
noncomputable def e241x2699 : Entry := ⟨((540,-1920,3015),(-3540,135,720),(495,3060,1860)),0,0,163⟩
/-- Rotation entry 2700 in the panel certificates modulo 241. -/
noncomputable def e241x2700 : Entry := ⟨((-540,-1920,3015),(3540,135,720),(-495,3060,1860)),0,0,170⟩
/-- Rotation entry 2701 in the panel certificates modulo 241. -/
noncomputable def e241x2701 : Entry :=
  ⟨((1260,2880,1785),(3060,-1785,720),(-1455,-1260,3060)),0,0,212⟩
/-- Rotation entry 2702 in the panel certificates modulo 241. -/
noncomputable def e241x2702 : Entry :=
  ⟨((1285,2590,2170),(-3290,430,1435),(-770,2485,-2510)),1,0,52⟩
/-- Rotation entry 2703 in the panel certificates modulo 241. -/
noncomputable def e241x2703 : Entry :=
  ⟨((1835,1730,-2590),(-2690,-635,-2330),(-1570,3110,965)),1,0,85⟩
/-- Rotation entry 2704 in the panel certificates modulo 241. -/
noncomputable def e241x2704 : Entry :=
  ⟨((2170,1435,-2510),(-2590,-430,-2485),(-1285,3290,770)),1,0,152⟩
/-- Rotation entry 2705 in the panel certificates modulo 241. -/
noncomputable def e241x2705 : Entry :=
  ⟨((-190,2885,-2170),(-2770,-1510,-1765),(-2315,1570,2290)),1,0,155⟩
/-- Rotation entry 2706 in the panel certificates modulo 241. -/
noncomputable def e241x2706 : Entry := ⟨((3550,475,490),(250,1510,-3275),(635,-3250,-1450)),1,0,156⟩
/-- Rotation entry 2707 in the panel certificates modulo 241. -/
noncomputable def e241x2707 : Entry :=
  ⟨((-2795,2290,-110),(-610,-910,-3445),(2210,2645,-1090)),1,0,175⟩
/-- Rotation entry 2708 in the panel certificates modulo 241. -/
noncomputable def e241x2708 : Entry :=
  ⟨((310,2395,-2690),(-3355,-790,-1090),(-1310,2590,2155)),1,0,215⟩
/-- Rotation entry 2709 in the panel certificates modulo 241. -/
noncomputable def e241x2709 : Entry := ⟨((-965,610,3430),(-3470,-485,-890),(310,-3530,715)),1,0,220⟩
/-- Rotation entry 2710 in the panel certificates modulo 241. -/
noncomputable def e241x2710 : Entry := ⟨((-965,3430,610),(-3470,-890,-485),(310,715,-3530)),1,0,223⟩
/-- Rotation entry 2711 in the panel certificates modulo 241. -/
noncomputable def e241x2711 : Entry :=
  ⟨((-3115,1070,1490),(-610,2165,-2830),(1730,2690,1685)),1,0,226⟩
/-- Rotation entry 2712 in the panel certificates modulo 241. -/
noncomputable def e241x2712 : Entry :=
  ⟨((-2745,2268,624),(-2340,-2535,-1080),(-240,-1224,3393)),0,5,15⟩
/-- Rotation entry 2713 in the panel certificates modulo 241. -/
noncomputable def e241x2713 : Entry :=
  ⟨((1575,3156,-792),(300,-1017,-3456),(3240,-1440,705)),0,5,29⟩
/-- Rotation entry 2714 in the panel certificates modulo 241. -/
noncomputable def e241x2714 : Entry :=
  ⟨((1185,3240,-1080),(3240,-1428,-729),(1080,729,3372)),0,5,31⟩
/-- Rotation entry 2715 in the panel certificates modulo 241. -/
noncomputable def e241x2715 : Entry :=
  ⟨((-240,2340,2745),(-3600,-327,-36),(225,-2736,2352)),0,5,112⟩
/-- Rotation entry 2716 in the panel certificates modulo 241. -/
noncomputable def e241x2716 : Entry :=
  ⟨((2385,-2340,1380),(-2700,-1839,1548),(300,2052,2961)),0,5,180⟩
/-- Rotation entry 2717 in the panel certificates modulo 241. -/
noncomputable def e241x2717 : Entry := ⟨((-2485,770,2510),(2330,-946,2597),(1210,3403,154)),1,5,28⟩
/-- Rotation entry 2718 in the panel certificates modulo 241. -/
noncomputable def e241x2718 : Entry :=
  ⟨((2340,1455,2340),(1080,2340,-2535),(-2535,2340,1080)),0,0,35⟩
/-- Rotation entry 2719 in the panel certificates modulo 241. -/
noncomputable def e241x2719 : Entry :=
  ⟨((135,-720,3540),(3060,-1860,-495),(-1920,-3015,-540)),0,0,87⟩
/-- Rotation entry 2720 in the panel certificates modulo 241. -/
noncomputable def e241x2720 : Entry :=
  ⟨((-3115,1490,1070),(-610,-2830,2165),(1730,1685,2690)),1,0,216⟩
/-- Rotation entry 2721 in the panel certificates modulo 241. -/
noncomputable def e241x2721 : Entry :=
  ⟨((-1185,3240,-1080),(-3240,-1428,-729),(-1080,729,3372)),0,5,26⟩
/-- Rotation entry 2722 in the panel certificates modulo 241. -/
noncomputable def e241x2722 : Entry :=
  ⟨((-1440,3312,-159),(-3015,-1380,-1440),(1380,441,-3312)),0,5,135⟩
/-- Rotation entry 2723 in the panel certificates modulo 241. -/
noncomputable def e241x2723 : Entry := ⟨((3445,-806,742),(-610,-3445,-910),(-910,-742,3419)),1,5,89⟩
/-- Rotation entry 2724 in the panel certificates modulo 241. -/
noncomputable def e241x2724 : Entry := ⟨((-2410,1205,-2410),(-2410,482,2651),(1205,3374,482)),1,5,0⟩
/-- Rotation entry 2725 in the panel certificates modulo 241. -/
noncomputable def e241x2725 : Entry := ⟨((1205,482,-3374),(-2410,2651,-482),(2410,2410,1205)),2,5,0⟩
/-- Rotation entry 2726 in the panel certificates modulo 241. -/
noncomputable def e241x2726 : Entry :=
  ⟨((-1440,3135,-1080),(3240,1080,-1185),(705,1440,3240)),0,0,19⟩
/-- Rotation entry 2727 in the panel certificates modulo 241. -/
noncomputable def e241x2727 : Entry :=
  ⟨((-705,3240,1440),(1440,-1080,3135),(3240,1185,-1080)),0,0,24⟩
/-- Rotation entry 2728 in the panel certificates modulo 241. -/
noncomputable def e241x2728 : Entry :=
  ⟨((-1080,3135,1440),(1185,-1080,3240),(-3240,-1440,705)),0,0,28⟩
/-- Rotation entry 2729 in the panel certificates modulo 241. -/
noncomputable def e241x2729 : Entry :=
  ⟨((1080,3135,1440),(-1185,-1080,3240),(3240,-1440,705)),0,0,29⟩
/-- Rotation entry 2730 in the panel certificates modulo 241. -/
noncomputable def e241x2730 : Entry :=
  ⟨((-540,3345,1260),(2520,1260,-2265),(-2535,540,-2520)),0,0,40⟩
/-- Rotation entry 2731 in the panel certificates modulo 241. -/
noncomputable def e241x2731 : Entry :=
  ⟨((3345,1260,540),(-540,2520,-2535),(-1260,2265,2520)),0,0,64⟩
/-- Rotation entry 2732 in the panel certificates modulo 241. -/
noncomputable def e241x2732 : Entry := ⟨((0,3135,1800),(0,1800,-3135),(-3615,0,0)),0,0,65⟩
/-- Rotation entry 2733 in the panel certificates modulo 241. -/
noncomputable def e241x2733 : Entry :=
  ⟨((-720,3015,-1860),(-135,-1920,-3060),(-3540,-540,495)),0,0,85⟩
/-- Rotation entry 2734 in the panel certificates modulo 241. -/
noncomputable def e241x2734 : Entry :=
  ⟨((-2340,1380,2385),(2745,1440,1860),(-240,3015,-1980)),0,0,108⟩
/-- Rotation entry 2735 in the panel certificates modulo 241. -/
noncomputable def e241x2735 : Entry :=
  ⟨((1260,3000,-1575),(3375,-1260,300),(-300,-1575,-3240)),0,0,127⟩
/-- Rotation entry 2736 in the panel certificates modulo 241. -/
noncomputable def e241x2736 : Entry :=
  ⟨((1260,3000,1575),(-300,-1575,3240),(3375,-1260,-300)),0,0,129⟩
/-- Rotation entry 2737 in the panel certificates modulo 241. -/
noncomputable def e241x2737 : Entry :=
  ⟨((-1260,3000,1575),(300,-1575,3240),(-3375,-1260,-300)),0,0,132⟩
/-- Rotation entry 2738 in the panel certificates modulo 241. -/
noncomputable def e241x2738 : Entry :=
  ⟨((-1260,3000,-1575),(-3375,-1260,300),(300,-1575,-3240)),0,0,134⟩
/-- Rotation entry 2739 in the panel certificates modulo 241. -/
noncomputable def e241x2739 : Entry :=
  ⟨((-1380,2385,-2340),(-3015,-1980,-240),(-1440,1860,2745)),0,0,136⟩
/-- Rotation entry 2740 in the panel certificates modulo 241. -/
noncomputable def e241x2740 : Entry :=
  ⟨((-1920,3060,-135),(-3015,-1860,720),(-540,-495,-3540)),0,0,140⟩
/-- Rotation entry 2741 in the panel certificates modulo 241. -/
noncomputable def e241x2741 : Entry :=
  ⟨((-3015,1920,-540),(-1860,-3060,-495),(-720,-135,3540)),0,0,147⟩
/-- Rotation entry 2742 in the panel certificates modulo 241. -/
noncomputable def e241x2742 : Entry :=
  ⟨((-240,2340,-2745),(-1980,-2385,-1860),(-3015,1380,1440)),0,0,150⟩
/-- Rotation entry 2743 in the panel certificates modulo 241. -/
noncomputable def e241x2743 : Entry :=
  ⟨((240,3015,1980),(2745,-1440,1860),(2340,1380,-2385)),0,0,155⟩
/-- Rotation entry 2744 in the panel certificates modulo 241. -/
noncomputable def e241x2744 : Entry :=
  ⟨((1860,2385,-1980),(2745,-2340,-240),(-1440,-1380,-3015)),0,0,157⟩
/-- Rotation entry 2745 in the panel certificates modulo 241. -/
noncomputable def e241x2745 : Entry :=
  ⟨((495,3540,-540),(-1860,720,3015),(-3060,135,-1920)),0,0,164⟩
/-- Rotation entry 2746 in the panel certificates modulo 241. -/
noncomputable def e241x2746 : Entry :=
  ⟨((1455,3060,1260),(1260,-1785,2880),(-3060,720,1785)),0,0,211⟩
/-- Rotation entry 2747 in the panel certificates modulo 241. -/
noncomputable def e241x2747 : Entry :=
  ⟨((-1785,3060,-720),(-1260,-1455,-3060),(-2880,-1260,1785)),0,0,215⟩
/-- Rotation entry 2748 in the panel certificates modulo 241. -/
noncomputable def e241x2748 : Entry :=
  ⟨((-1260,3060,-1455),(1785,-720,-3060),(-2880,-1785,-1260)),0,0,219⟩
/-- Rotation entry 2749 in the panel certificates modulo 241. -/
noncomputable def e241x2749 : Entry :=
  ⟨((1785,2880,1260),(720,-1785,3060),(-3060,1260,1455)),0,0,220⟩
/-- Rotation entry 2750 in the panel certificates modulo 241. -/
noncomputable def e241x2750 : Entry :=
  ⟨((-1260,1455,-3060),(2880,-1260,-1785),(1785,3060,720)),0,0,224⟩
/-- Rotation entry 2751 in the panel certificates modulo 241. -/
noncomputable def e241x2751 : Entry :=
  ⟨((1260,1455,-3060),(-2880,-1260,-1785),(-1785,3060,720)),0,0,229⟩
/-- Rotation entry 2752 in the panel certificates modulo 241. -/
noncomputable def e241x2752 : Entry :=
  ⟨((1260,1785,2880),(3060,720,-1785),(-1455,3060,-1260)),0,0,232⟩
/-- Rotation entry 2753 in the panel certificates modulo 241. -/
noncomputable def e241x2753 : Entry :=
  ⟨((1510,1570,2885),(2770,-2315,-190),(1765,2290,-2170)),2,0,9⟩
/-- Rotation entry 2754 in the panel certificates modulo 241. -/
noncomputable def e241x2754 : Entry :=
  ⟨((-1510,2885,1570),(-2770,-190,-2315),(-1765,-2170,2290)),2,0,11⟩
/-- Rotation entry 2755 in the panel certificates modulo 241. -/
noncomputable def e241x2755 : Entry := ⟨((1370,1685,2890),(-3310,230,1435),(485,-3190,1630)),2,0,16⟩
/-- Rotation entry 2756 in the panel certificates modulo 241. -/
noncomputable def e241x2756 : Entry :=
  ⟨((-1010,2725,2150),(1150,-1850,2885),(-3275,-1490,350)),2,0,30⟩
/-- Rotation entry 2757 in the panel certificates modulo 241. -/
noncomputable def e241x2757 : Entry :=
  ⟨((-1010,3355,890),(1045,-590,3410),(-3310,-1210,805)),2,0,31⟩
/-- Rotation entry 2758 in the panel certificates modulo 241. -/
noncomputable def e241x2758 : Entry := ⟨((2590,2170,-1285),(2485,-2510,770),(430,1435,3290)),2,0,32⟩
/-- Rotation entry 2759 in the panel certificates modulo 241. -/
noncomputable def e241x2759 : Entry := ⟨((-190,3605,190),(-3610,-190,-5),(5,-190,3610)),2,0,36⟩
/-- Rotation entry 2760 in the panel certificates modulo 241. -/
noncomputable def e241x2760 : Entry :=
  ⟨((1490,3275,-350),(-2725,1010,-2150),(1850,-1150,-2885)),2,0,53⟩
/-- Rotation entry 2761 in the panel certificates modulo 241. -/
noncomputable def e241x2761 : Entry :=
  ⟨((-1595,3190,590),(1210,1195,-3190),(-3010,-1210,-1595)),2,0,61⟩
/-- Rotation entry 2762 in the panel certificates modulo 241. -/
noncomputable def e241x2762 : Entry :=
  ⟨((2690,2165,-1070),(1730,-610,3115),(1685,-2830,-1490)),2,0,69⟩
/-- Rotation entry 2763 in the panel certificates modulo 241. -/
noncomputable def e241x2763 : Entry := ⟨((715,3430,890),(-3530,610,485),(310,-965,3470)),2,0,70⟩
/-- Rotation entry 2764 in the panel certificates modulo 241. -/
noncomputable def e241x2764 : Entry :=
  ⟨((1765,1510,-2770),(-2290,-1570,-2315),(-2170,2885,190)),2,0,71⟩
/-- Rotation entry 2765 in the panel certificates modulo 241. -/
noncomputable def e241x2765 : Entry :=
  ⟨((1835,2870,1210),(3110,-1765,-530),(170,1310,-3365)),2,0,80⟩
/-- Rotation entry 2766 in the panel certificates modulo 241. -/
noncomputable def e241x2766 : Entry := ⟨((-2390,910,2555),(-805,-3490,490),(2590,-245,2510)),2,0,86⟩
/-- Rotation entry 2767 in the panel certificates modulo 241. -/
noncomputable def e241x2767 : Entry :=
  ⟨((3365,530,1210),(-170,-3110,1835),(-1310,1765,2870)),2,0,87⟩
/-- Rotation entry 2768 in the panel certificates modulo 241. -/
noncomputable def e241x2768 : Entry := ⟨((-635,3250,-1450),(3550,475,-490),(250,1510,3275)),2,0,106⟩
/-- Rotation entry 2769 in the panel certificates modulo 241. -/
noncomputable def e241x2769 : Entry :=
  ⟨((805,-890,3410),(3310,-1010,-1045),(1210,3355,590)),2,0,109⟩
/-- Rotation entry 2770 in the panel certificates modulo 241. -/
noncomputable def e241x2770 : Entry :=
  ⟨((-590,3355,-1210),(1045,-1010,-3310),(-3410,-890,-805)),2,0,111⟩
/-- Rotation entry 2771 in the panel certificates modulo 241. -/
noncomputable def e241x2771 : Entry :=
  ⟨((-2450,2635,350),(-875,-350,-3490),(-2510,-2450,875)),2,0,119⟩
/-- Rotation entry 2772 in the panel certificates modulo 241. -/
noncomputable def e241x2772 : Entry :=
  ⟨((1570,2290,2315),(1510,1765,-2770),(2885,-2170,190)),2,0,126⟩
/-- Rotation entry 2773 in the panel certificates modulo 241. -/
noncomputable def e241x2773 : Entry :=
  ⟨((155,110,3610),(-1190,-3410,155),(3410,-1195,-110)),2,0,142⟩
/-- Rotation entry 2774 in the panel certificates modulo 241. -/
noncomputable def e241x2774 : Entry :=
  ⟨((-3115,1730,610),(-1490,-1685,-2830),(1070,2690,-2165)),2,0,152⟩
/-- Rotation entry 2775 in the panel certificates modulo 241. -/
noncomputable def e241x2775 : Entry :=
  ⟨((1285,-770,3290),(-2590,-2485,430),(-2170,2510,1435)),2,0,156⟩
/-- Rotation entry 2776 in the panel certificates modulo 241. -/
noncomputable def e241x2776 : Entry :=
  ⟨((-1210,2165,-2630),(-2485,-2470,-890),(-2330,1510,2315)),2,0,160⟩
/-- Rotation entry 2777 in the panel certificates modulo 241. -/
noncomputable def e241x2777 : Entry :=
  ⟨((-2165,1870,2210),(-1870,-3010,715),(-2210,715,-2770)),2,0,166⟩
/-- Rotation entry 2778 in the panel certificates modulo 241. -/
noncomputable def e241x2778 : Entry :=
  ⟨((-1150,3275,-1010),(2885,350,-2150),(1850,1490,2725)),2,0,170⟩
/-- Rotation entry 2779 in the panel certificates modulo 241. -/
noncomputable def e241x2779 : Entry :=
  ⟨((610,3445,-910),(-2795,-110,-2290),(-2210,1090,2645)),2,0,171⟩
/-- Rotation entry 2780 in the panel certificates modulo 241. -/
noncomputable def e241x2780 : Entry :=
  ⟨((-1570,3110,-965),(-1835,-1730,-2590),(2690,635,-2330)),2,0,175⟩
/-- Rotation entry 2781 in the panel certificates modulo 241. -/
noncomputable def e241x2781 : Entry := ⟨((-715,890,3430),(3530,485,610),(-310,3470,-965)),2,0,185⟩
/-- Rotation entry 2782 in the panel certificates modulo 241. -/
noncomputable def e241x2782 : Entry := ⟨((2590,805,2390),(-2510,490,2555),(-245,3490,-910)),2,0,190⟩
/-- Rotation entry 2783 in the panel certificates modulo 241. -/
noncomputable def e241x2783 : Entry :=
  ⟨((-3445,110,1090),(-610,2795,-2210),(910,2290,2645)),2,0,191⟩
/-- Rotation entry 2784 in the panel certificates modulo 241. -/
noncomputable def e241x2784 : Entry :=
  ⟨((790,2590,-2395),(-1090,-2155,-2690),(3355,-1310,-310)),2,0,194⟩
/-- Rotation entry 2785 in the panel certificates modulo 241. -/
noncomputable def e241x2785 : Entry :=
  ⟨((155,3290,-1490),(-2410,1205,2410),(-2690,-890,-2245)),2,0,205⟩
/-- Rotation entry 2786 in the panel certificates modulo 241. -/
noncomputable def e241x2786 : Entry :=
  ⟨((2590,2395,-790),(2155,-2690,-1090),(-1310,310,-3355)),2,0,206⟩
/-- Rotation entry 2787 in the panel certificates modulo 241. -/
noncomputable def e241x2787 : Entry := ⟨((3470,485,-890),(310,-3530,-715),(965,-610,3430)),2,0,226⟩
/-- Rotation entry 2788 in the panel certificates modulo 241. -/
noncomputable def e241x2788 : Entry :=
  ⟨((1440,2169,-2508),(1080,-2892,-1881),(-3135,0,-1800)),0,5,2⟩
/-- Rotation entry 2789 in the panel certificates modulo 241. -/
noncomputable def e241x2789 : Entry :=
  ⟨((-240,3393,1224),(-2745,624,-2268),(2340,1080,-2535)),0,5,13⟩
/-- Rotation entry 2790 in the panel certificates modulo 241. -/
noncomputable def e241x2790 : Entry :=
  ⟨((2385,2676,468),(1380,-657,-3276),(-2340,2340,-1455)),0,5,43⟩
/-- Rotation entry 2791 in the panel certificates modulo 241. -/
noncomputable def e241x2791 : Entry := ⟨((540,999,3432),(-2535,-2340,1080),(2520,-2568,351)),0,5,45⟩
/-- Rotation entry 2792 in the panel certificates modulo 241. -/
noncomputable def e241x2792 : Entry :=
  ⟨((1440,3240,-705),(2745,-1596,-1728),(1860,-153,3096)),0,5,52⟩
/-- Rotation entry 2793 in the panel certificates modulo 241. -/
noncomputable def e241x2793 : Entry :=
  ⟨((-1980,1617,2556),(-2385,1044,-2508),(-1860,-3060,495)),0,5,113⟩
/-- Rotation entry 2794 in the panel certificates modulo 241. -/
noncomputable def e241x2794 : Entry :=
  ⟨((-240,2745,-2340),(-225,-2352,-2736),(-3600,-36,327)),0,5,120⟩
/-- Rotation entry 2795 in the panel certificates modulo 241. -/
noncomputable def e241x2795 : Entry :=
  ⟨((-2385,2508,1044),(1980,2556,-1617),(1860,495,3060)),0,5,121⟩
/-- Rotation entry 2796 in the panel certificates modulo 241. -/
noncomputable def e241x2796 : Entry :=
  ⟨((2265,2772,-504),(1260,-1575,-3000),(-2520,1704,-1953)),0,5,130⟩
/-- Rotation entry 2797 in the panel certificates modulo 241. -/
noncomputable def e241x2797 : Entry :=
  ⟨((-2265,2772,-504),(-1260,-1575,-3000),(2520,1704,-1953)),0,5,131⟩
/-- Rotation entry 2798 in the panel certificates modulo 241. -/
noncomputable def e241x2798 : Entry :=
  ⟨((-3015,540,1920),(540,-3129,1728),(1920,1728,2529)),0,5,146⟩
/-- Rotation entry 2799 in the panel certificates modulo 241. -/
noncomputable def e241x2799 : Entry :=
  ⟨((3240,1575,300),(705,-792,-3456),(1440,-3156,1017)),0,5,162⟩
/-- Rotation entry 2800 in the panel certificates modulo 241. -/
noncomputable def e241x2800 : Entry := ⟨((540,3564,-273),(3540,-495,540),(495,-348,-3564)),0,5,178⟩
/-- Rotation entry 2801 in the panel certificates modulo 241. -/
noncomputable def e241x2801 : Entry :=
  ⟨((300,2052,2961),(-2700,-1839,1548),(2385,-2340,1380)),0,5,180⟩
/-- Rotation entry 2802 in the panel certificates modulo 241. -/
noncomputable def e241x2802 : Entry :=
  ⟨((-2400,2079,-1728),(-135,-2400,-2700),(2700,1728,-1671)),0,5,203⟩
/-- Rotation entry 2803 in the panel certificates modulo 241. -/
noncomputable def e241x2803 : Entry := ⟨((3540,729,72),(135,-300,-3600),(720,-3528,321)),0,5,208⟩
/-- Rotation entry 2804 in the panel certificates modulo 241. -/
noncomputable def e241x2804 : Entry :=
  ⟨((2400,2079,-1728),(135,-2400,-2700),(-2700,1728,-1671)),0,5,210⟩
/-- Rotation entry 2805 in the panel certificates modulo 241. -/
noncomputable def e241x2805 : Entry :=
  ⟨((1785,1260,2880),(-2880,-672,2079),(-1260,3321,-672)),0,5,223⟩
/-- Rotation entry 2806 in the panel certificates modulo 241. -/
noncomputable def e241x2806 : Entry := ⟨((2410,1205,-2410),(2410,482,2651),(-1205,3374,482)),4,5,0⟩
/-- Rotation entry 2807 in the panel certificates modulo 241. -/
noncomputable def e241x2807 : Entry :=
  ⟨((-2410,2651,-482),(1205,482,-3374),(-2410,-2410,-1205)),2,5,0⟩
/-- Rotation entry 2808 in the panel certificates modulo 241. -/
noncomputable def e241x2808 : Entry := ⟨((3374,1205,482),(482,-2410,2651),(1205,-2410,-2410)),1,2,0⟩
/-- Rotation entry 2809 in the panel certificates modulo 241. -/
noncomputable def e241x2809 : Entry :=
  ⟨((-2651,2410,482),(-2410,-2410,-1205),(-482,-1205,3374)),2,2,0⟩
/-- Rotation entry 2810 in the panel certificates modulo 241. -/
noncomputable def e241x2810 : Entry :=
  ⟨((1205,2410,-2410),(3374,-1205,482),(-482,-2410,-2651)),3,2,0⟩
/-- Rotation entry 2811 in the panel certificates modulo 241. -/
noncomputable def e241x2811 : Entry :=
  ⟨((-2410,2410,-1205),(-2651,-2410,482),(-482,1205,3374)),4,2,0⟩
/-- Rotation entry 2812 in the panel certificates modulo 241. -/
noncomputable def e241x2812 : Entry :=
  ⟨((300,3240,-1575),(-1260,1575,3000),(3375,300,1260)),0,0,130⟩
/-- Rotation entry 2813 in the panel certificates modulo 241. -/
noncomputable def e241x2813 : Entry :=
  ⟨((135,2400,2700),(-300,2700,-2385),(-3600,-135,300)),0,0,203⟩
/-- Rotation entry 2814 in the panel certificates modulo 241. -/
noncomputable def e241x2814 : Entry :=
  ⟨((610,3115,-1730),(2830,-1490,-1685),(-2165,-1070,-2690)),1,0,142⟩
/-- Rotation entry 2815 in the panel certificates modulo 241. -/
noncomputable def e241x2815 : Entry := ⟨((475,490,3550),(1510,-3275,250),(3250,1450,-635)),1,0,150⟩
/-- Rotation entry 2816 in the panel certificates modulo 241. -/
noncomputable def e241x2816 : Entry := ⟨((3410,155,1190),(-1195,110,3410),(-110,3610,-155)),1,0,157⟩
/-- Rotation entry 2817 in the panel certificates modulo 241. -/
noncomputable def e241x2817 : Entry :=
  ⟨((-1675,-1150,2990),(-1150,3365,650),(2990,650,1925)),1,0,224⟩
/-- Rotation entry 2818 in the panel certificates modulo 241. -/
noncomputable def e241x2818 : Entry :=
  ⟨((2265,1260,-2520),(-2520,2352,-1089),(1260,2439,2352)),0,5,8⟩
/-- Rotation entry 2819 in the panel certificates modulo 241. -/
noncomputable def e241x2819 : Entry := ⟨((3375,516,1188),(-300,3537,-684),(-1260,540,3345)),0,5,11⟩
/-- Rotation entry 2820 in the panel certificates modulo 241. -/
noncomputable def e241x2820 : Entry :=
  ⟨((-1575,3156,-792),(-300,-1017,-3456),(-3240,-1440,705)),0,5,28⟩
/-- Rotation entry 2821 in the panel certificates modulo 241. -/
noncomputable def e241x2821 : Entry :=
  ⟨((3540,495,-540),(-495,-348,-3564),(-540,3564,-273)),0,5,171⟩
/-- Rotation entry 2822 in the panel certificates modulo 241. -/
noncomputable def e241x2822 : Entry := ⟨((3610,-170,85),(-85,-2890,-2170),(170,2165,-2890)),1,0,11⟩
/-- Rotation entry 2823 in the panel certificates modulo 241. -/
noncomputable def e241x2823 : Entry :=
  ⟨((2770,715,-2210),(-2210,1870,-2165),(715,3010,1870)),1,0,86⟩
/-- Rotation entry 2824 in the panel certificates modulo 241. -/
noncomputable def e241x2824 : Entry := ⟨((475,490,3550),(-1510,3275,-250),(3250,1450,-635)),1,0,150⟩
/-- Rotation entry 2825 in the panel certificates modulo 241. -/
noncomputable def e241x2825 : Entry :=
  ⟨((2170,1435,-2510),(2590,430,2485),(-1285,3290,770)),1,0,152⟩
/-- Rotation entry 2826 in the panel certificates modulo 241. -/
noncomputable def e241x2826 : Entry :=
  ⟨((-910,2645,-2290),(610,-2210,-2795),(3445,1090,-110)),1,0,194⟩
/-- Rotation entry 2827 in the panel certificates modulo 241. -/
noncomputable def e241x2827 : Entry :=
  ⟨((-1150,3365,650),(-1675,-1150,2990),(-2990,-650,-1925)),1,0,224⟩
/-- Rotation entry 2828 in the panel certificates modulo 241. -/
noncomputable def e241x2828 : Entry := ⟨((-3240,705,1440),(-300,-3456,1017),(1575,792,3156)),0,5,32⟩
/-- Rotation entry 2829 in the panel certificates modulo 241. -/
noncomputable def e241x2829 : Entry := ⟨((2535,-1224,2268),(-2340,240,2745),(1080,3393,624)),0,5,69⟩
/-- Rotation entry 2830 in the panel certificates modulo 241. -/
noncomputable def e241x2830 : Entry := ⟨((965,-310,3470),(610,-3530,-485),(3430,715,-890)),1,0,111⟩
/-- Rotation entry 2831 in the panel certificates modulo 241. -/
noncomputable def e241x2831 : Entry := ⟨((245,2510,-2590),(-910,2555,2390),(3490,490,805)),1,0,146⟩
/-- Rotation entry 2832 in the panel certificates modulo 241. -/
noncomputable def e241x2832 : Entry :=
  ⟨((1435,1630,2890),(3310,-485,-1370),(230,-3190,1685)),1,0,160⟩
/-- Rotation entry 2833 in the panel certificates modulo 241. -/
noncomputable def e241x2833 : Entry := ⟨((490,805,3490),(2510,-2590,245),(2555,2390,-910)),1,0,170⟩
/-- Rotation entry 2834 in the panel certificates modulo 241. -/
noncomputable def e241x2834 : Entry :=
  ⟨((1925,2990,650),(650,-1150,3365),(2990,-1675,-1150)),1,0,227⟩
/-- Rotation entry 2835 in the panel certificates modulo 241. -/
noncomputable def e241x2835 : Entry :=
  ⟨((-1630,485,3190),(-1435,-3310,-230),(2890,-1370,1685)),2,0,35⟩
/-- Rotation entry 2836 in the panel certificates modulo 241. -/
noncomputable def e241x2836 : Entry :=
  ⟨((1730,-610,3115),(2690,2165,-1070),(-1685,2830,1490)),2,0,69⟩
/-- Rotation entry 2837 in the panel certificates modulo 241. -/
noncomputable def e241x2837 : Entry := ⟨((2030,2990,85),(2885,-1930,-1010),(-790,635,-3470)),2,0,89⟩
/-- Rotation entry 2838 in the panel certificates modulo 241. -/
noncomputable def e241x2838 : Entry := ⟨((3430,-890,-715),(-610,485,-3530),(965,3470,310)),2,0,118⟩
/-- Rotation entry 2839 in the panel certificates modulo 241. -/
noncomputable def e241x2839 : Entry :=
  ⟨((1070,2690,-2165),(-1490,-1685,-2830),(-3115,1730,610)),2,0,152⟩
/-- Rotation entry 2840 in the panel certificates modulo 241. -/
noncomputable def e241x2840 : Entry := ⟨((-485,610,3530),(3470,965,310),(-890,3430,-715)),2,0,155⟩
/-- Rotation entry 2841 in the panel certificates modulo 241. -/
noncomputable def e241x2841 : Entry :=
  ⟨((-2330,1510,2315),(-2485,-2470,-890),(-1210,2165,-2630)),2,0,160⟩
/-- Rotation entry 2842 in the panel certificates modulo 241. -/
noncomputable def e241x2842 : Entry :=
  ⟨((155,3290,-1490),(-2410,1205,2410),(2690,890,2245)),2,0,205⟩
/-- Rotation entry 2843 in the panel certificates modulo 241. -/
noncomputable def e241x2843 : Entry :=
  ⟨((2690,1685,-1730),(-1070,-1490,-3115),(2165,-2830,610)),2,0,224⟩
/-- Rotation entry 2844 in the panel certificates modulo 241. -/
noncomputable def e241x2844 : Entry :=
  ⟨((-1310,2590,-2155),(3355,790,-1090),(310,2395,2690)),2,0,229⟩
/-- Rotation entry 2845 in the panel certificates modulo 241. -/
noncomputable def e241x2845 : Entry :=
  ⟨((-1150,2990,1675),(650,1925,-2990),(3365,650,1150)),2,0,232⟩
/-- Rotation entry 2846 in the panel certificates modulo 241. -/
noncomputable def e241x2846 : Entry :=
  ⟨((-225,3024,-1968),(-3600,-57,324),(-240,-1980,-3015)),0,5,109⟩
/-- Rotation entry 2847 in the panel certificates modulo 241. -/
noncomputable def e241x2847 : Entry := ⟨((540,3540,495),(3345,-324,-1332),(1260,-657,3324)),0,5,114⟩
/-- Rotation entry 2848 in the panel certificates modulo 241. -/
noncomputable def e241x2848 : Entry :=
  ⟨((-3015,1920,-540),(1920,2529,-1728),(540,1728,3129)),0,5,147⟩
/-- Rotation entry 2849 in the panel certificates modulo 241. -/
noncomputable def e241x2849 : Entry :=
  ⟨((1440,3312,-159),(3015,-1380,-1440),(-1380,441,-3312)),0,5,150⟩
/-- Rotation entry 2850 in the panel certificates modulo 241. -/
noncomputable def e241x2850 : Entry :=
  ⟨((-135,2400,-2700),(-1920,2241,2088),(3060,1512,1191)),0,5,188⟩
/-- Rotation entry 2851 in the panel certificates modulo 241. -/
noncomputable def e241x2851 : Entry :=
  ⟨((-1435,3038,1334),(-3310,-1210,-805),(230,1541,-3262)),1,5,32⟩
/-- Rotation entry 2852 in the panel certificates modulo 241. -/
noncomputable def e241x2852 : Entry := ⟨((135,3540,720),(1920,540,-3015),(3060,-495,1860)),0,0,83⟩
/-- Rotation entry 2853 in the panel certificates modulo 241. -/
noncomputable def e241x2853 : Entry :=
  ⟨((-1860,720,3015),(-3060,135,-1920),(-495,-3540,540)),0,0,164⟩
/-- Rotation entry 2854 in the panel certificates modulo 241. -/
noncomputable def e241x2854 : Entry := ⟨((-1010,-890,3355),(3310,805,1210),(-1045,3410,590)),1,0,30⟩
/-- Rotation entry 2855 in the panel certificates modulo 241. -/
noncomputable def e241x2855 : Entry :=
  ⟨((1285,2170,2590),(-3290,1435,430),(-770,-2510,2485)),1,0,55⟩
/-- Rotation entry 2856 in the panel certificates modulo 241. -/
noncomputable def e241x2856 : Entry := ⟨((-3275,1510,250),(-1450,-3250,635),(490,475,3550)),1,0,69⟩
/-- Rotation entry 2857 in the panel certificates modulo 241. -/
noncomputable def e241x2857 : Entry :=
  ⟨((-1210,2165,2630),(-2485,-2470,890),(2330,-1510,2315)),1,0,77⟩
/-- Rotation entry 2858 in the panel certificates modulo 241. -/
noncomputable def e241x2858 : Entry :=
  ⟨((350,2150,2885),(-1490,2725,-1850),(-3275,-1010,1150)),1,0,87⟩
/-- Rotation entry 2859 in the panel certificates modulo 241. -/
noncomputable def e241x2859 : Entry :=
  ⟨((3410,1190,155),(1195,-3410,-110),(-110,-155,3610)),1,0,107⟩
/-- Rotation entry 2860 in the panel certificates modulo 241. -/
noncomputable def e241x2860 : Entry := ⟨((475,3550,490),(1510,250,-3275),(3250,-635,1450)),1,0,117⟩
/-- Rotation entry 2861 in the panel certificates modulo 241. -/
noncomputable def e241x2861 : Entry :=
  ⟨((2330,2315,-1510),(1210,-2630,-2165),(-2485,890,-2470)),1,0,159⟩
/-- Rotation entry 2862 in the panel certificates modulo 241. -/
noncomputable def e241x2862 : Entry := ⟨((-3600,-36,327),(-240,2745,-2340),(225,2352,2736)),0,5,120⟩
/-- Rotation entry 2863 in the panel certificates modulo 241. -/
noncomputable def e241x2863 : Entry :=
  ⟨((3135,1728,504),(1440,-3015,1380),(1080,-996,-3303)),0,5,156⟩
/-- Rotation entry 2864 in the panel certificates modulo 241. -/
noncomputable def e241x2864 : Entry :=
  ⟨((-2410,482,2651),(-1205,-3374,-482),(-2410,1205,-2410)),1,5,0⟩
/-- Rotation entry 2865 in the panel certificates modulo 241. -/
noncomputable def e241x2865 : Entry := ⟨((0,3615,0),(3135,0,1800),(-1800,0,3135)),0,0,2⟩
/-- Rotation entry 2866 in the panel certificates modulo 241. -/
noncomputable def e241x2866 : Entry :=
  ⟨((-1440,-1080,3135),(3240,-1185,1080),(705,3240,1440)),0,0,17⟩
/-- Rotation entry 2867 in the panel certificates modulo 241. -/
noncomputable def e241x2867 : Entry :=
  ⟨((-3240,1440,705),(-1185,-1080,-3240),(-1080,-3135,1440)),0,0,30⟩
/-- Rotation entry 2868 in the panel certificates modulo 241. -/
noncomputable def e241x2868 : Entry :=
  ⟨((-3240,705,1440),(-1185,-3240,-1080),(-1080,1440,-3135)),0,0,32⟩
/-- Rotation entry 2869 in the panel certificates modulo 241. -/
noncomputable def e241x2869 : Entry :=
  ⟨((-2340,2340,-1455),(-1080,-2535,-2340),(-2535,-1080,2340)),0,0,43⟩
/-- Rotation entry 2870 in the panel certificates modulo 241. -/
noncomputable def e241x2870 : Entry :=
  ⟨((3345,540,1260),(-540,-2535,2520),(-1260,2520,2265)),0,0,62⟩
/-- Rotation entry 2871 in the panel certificates modulo 241. -/
noncomputable def e241x2871 : Entry :=
  ⟨((-1260,300,3375),(-1575,-3240,-300),(-3000,1575,-1260)),0,0,75⟩
/-- Rotation entry 2872 in the panel certificates modulo 241. -/
noncomputable def e241x2872 : Entry :=
  ⟨((-3000,-1575,1260),(-1260,-300,-3375),(-1575,3240,300)),0,0,82⟩
/-- Rotation entry 2873 in the panel certificates modulo 241. -/
noncomputable def e241x2873 : Entry := ⟨((1860,3015,720),(-495,-540,3540),(-3060,1920,-135)),0,0,95⟩
/-- Rotation entry 2874 in the panel certificates modulo 241. -/
noncomputable def e241x2874 : Entry := ⟨((540,3015,-1920),(-3540,720,135),(495,1860,3060)),0,0,96⟩
/-- Rotation entry 2875 in the panel certificates modulo 241. -/
noncomputable def e241x2875 : Entry :=
  ⟨((-3000,1575,1260),(1260,-300,3375),(-1575,-3240,300)),0,0,102⟩
/-- Rotation entry 2876 in the panel certificates modulo 241. -/
noncomputable def e241x2876 : Entry :=
  ⟨((-1440,1380,-3015),(2745,2340,-240),(-1860,2385,1980)),0,0,110⟩
/-- Rotation entry 2877 in the panel certificates modulo 241. -/
noncomputable def e241x2877 : Entry := ⟨((720,135,3540),(1860,3060,-495),(-3015,1920,540)),0,0,113⟩
/-- Rotation entry 2878 in the panel certificates modulo 241. -/
noncomputable def e241x2878 : Entry :=
  ⟨((-1380,-2340,2385),(-3015,-240,-1980),(-1440,2745,1860)),0,0,118⟩
/-- Rotation entry 2879 in the panel certificates modulo 241. -/
noncomputable def e241x2879 : Entry :=
  ⟨((-3015,-540,1920),(-1860,-495,-3060),(-720,3540,-135)),0,0,121⟩
/-- Rotation entry 2880 in the panel certificates modulo 241. -/
noncomputable def e241x2880 : Entry :=
  ⟨((300,1575,3240),(1260,3000,-1575),(3375,-1260,300)),0,0,127⟩
/-- Rotation entry 2881 in the panel certificates modulo 241. -/
noncomputable def e241x2881 : Entry :=
  ⟨((300,3240,1575),(1260,-1575,3000),(3375,300,-1260)),0,0,133⟩
/-- Rotation entry 2882 in the panel certificates modulo 241. -/
noncomputable def e241x2882 : Entry :=
  ⟨((-540,3540,-495),(-3015,-720,-1860),(-1920,135,3060)),0,0,137⟩
/-- Rotation entry 2883 in the panel certificates modulo 241. -/
noncomputable def e241x2883 : Entry := ⟨((720,3540,135),(1860,-495,3060),(-3015,540,1920)),0,0,146⟩
/-- Rotation entry 2884 in the panel certificates modulo 241. -/
noncomputable def e241x2884 : Entry := ⟨((1920,135,3060),(540,3540,-495),(-3015,720,1860)),0,0,148⟩
/-- Rotation entry 2885 in the panel certificates modulo 241. -/
noncomputable def e241x2885 : Entry :=
  ⟨((-135,720,3540),(1920,3015,-540),(-3060,1860,-495)),0,0,173⟩
/-- Rotation entry 2886 in the panel certificates modulo 241. -/
noncomputable def e241x2886 : Entry := ⟨((-720,3015,1860),(3540,540,495),(135,1920,-3060)),0,0,175⟩
/-- Rotation entry 2887 in the panel certificates modulo 241. -/
noncomputable def e241x2887 : Entry := ⟨((135,720,3540),(1920,-3015,540),(3060,1860,-495)),0,0,176⟩
/-- Rotation entry 2888 in the panel certificates modulo 241. -/
noncomputable def e241x2888 : Entry :=
  ⟨((-2340,2745,240),(-2385,-1860,-1980),(1380,1440,-3015)),0,0,186⟩
/-- Rotation entry 2889 in the panel certificates modulo 241. -/
noncomputable def e241x2889 : Entry := ⟨((-135,2400,2700),(300,2700,-2385),(3600,-135,300)),0,0,210⟩
/-- Rotation entry 2890 in the panel certificates modulo 241. -/
noncomputable def e241x2890 : Entry :=
  ⟨((1785,1260,2880),(720,3060,-1785),(-3060,1455,1260)),0,0,223⟩
/-- Rotation entry 2891 in the panel certificates modulo 241. -/
noncomputable def e241x2891 : Entry :=
  ⟨((-1785,-720,3060),(-1260,-3060,-1455),(-2880,1785,-1260)),0,0,228⟩
/-- Rotation entry 2892 in the panel certificates modulo 241. -/
noncomputable def e241x2892 : Entry :=
  ⟨((1455,1260,3060),(1260,2880,-1785),(-3060,1785,720)),0,0,234⟩
/-- Rotation entry 2893 in the panel certificates modulo 241. -/
noncomputable def e241x2893 : Entry := ⟨((240,3600,225),(-225,240,-3600),(3600,-225,-240)),0,0,236⟩
/-- Rotation entry 2894 in the panel certificates modulo 241. -/
noncomputable def e241x2894 : Entry := ⟨((-190,-5,3610),(3605,190,190),(-190,3610,-5)),4,0,16⟩
/-- Rotation entry 2895 in the panel certificates modulo 241. -/
noncomputable def e241x2895 : Entry := ⟨((1010,3355,-890),(-3310,1210,805),(1045,590,3410)),4,0,25⟩
/-- Rotation entry 2896 in the panel certificates modulo 241. -/
noncomputable def e241x2896 : Entry := ⟨((1010,-890,3355),(-3310,805,1210),(1045,3410,590)),4,0,27⟩
/-- Rotation entry 2897 in the panel certificates modulo 241. -/
noncomputable def e241x2897 : Entry :=
  ⟨((-1435,-230,3310),(-2890,-1685,-1370),(-1630,3190,-485)),4,0,38⟩
/-- Rotation entry 2898 in the panel certificates modulo 241. -/
noncomputable def e241x2898 : Entry :=
  ⟨((-1435,3310,-230),(-2890,-1370,-1685),(-1630,-485,3190)),4,0,45⟩
/-- Rotation entry 2899 in the panel certificates modulo 241. -/
noncomputable def e241x2899 : Entry := ⟨((-1285,2170,2590),(3290,1435,430),(770,-2510,2485)),4,0,50⟩
/-- Rotation entry 2900 in the panel certificates modulo 241. -/
noncomputable def e241x2900 : Entry := ⟨((-805,3310,1210),(3410,1045,-590),(890,-1010,3355)),4,0,52⟩
/-- Rotation entry 2901 in the panel certificates modulo 241. -/
noncomputable def e241x2901 : Entry := ⟨((-1285,2590,2170),(3290,430,1435),(770,2485,-2510)),4,0,53⟩
/-- Rotation entry 2902 in the panel certificates modulo 241. -/
noncomputable def e241x2902 : Entry := ⟨((-805,1210,3310),(3410,-590,1045),(890,3355,-1010)),4,0,55⟩
/-- Rotation entry 2903 in the panel certificates modulo 241. -/
noncomputable def e241x2903 : Entry :=
  ⟨((-85,-170,3610),(2170,-2890,-85),(-2890,-2165,-170)),4,0,60⟩
/-- Rotation entry 2904 in the panel certificates modulo 241. -/
noncomputable def e241x2904 : Entry := ⟨((-875,2510,2450),(3490,875,350),(-350,2450,-2635)),4,0,70⟩
/-- Rotation entry 2905 in the panel certificates modulo 241. -/
noncomputable def e241x2905 : Entry :=
  ⟨((-3355,-590,1210),(1010,1045,3310),(-890,3410,-805)),4,0,71⟩
/-- Rotation entry 2906 in the panel certificates modulo 241. -/
noncomputable def e241x2906 : Entry := ⟨((3275,1510,250),(1450,-3250,635),(-490,475,3550)),4,0,72⟩
/-- Rotation entry 2907 in the panel certificates modulo 241. -/
noncomputable def e241x2907 : Entry := ⟨((-2885,2030,-790),(1930,2990,635),(-1010,-85,3470)),4,0,77⟩
/-- Rotation entry 2908 in the panel certificates modulo 241. -/
noncomputable def e241x2908 : Entry :=
  ⟨((1210,2165,2630),(2485,-2470,890),(-2330,-1510,2315)),4,0,80⟩
/-- Rotation entry 2909 in the panel certificates modulo 241. -/
noncomputable def e241x2909 : Entry :=
  ⟨((-350,2150,2885),(1490,2725,-1850),(3275,-1010,1150)),4,0,86⟩
/-- Rotation entry 2910 in the panel certificates modulo 241. -/
noncomputable def e241x2910 : Entry :=
  ⟨((-2770,715,-2210),(2210,1870,-2165),(-715,3010,1870)),4,0,87⟩
/-- Rotation entry 2911 in the panel certificates modulo 241. -/
noncomputable def e241x2911 : Entry :=
  ⟨((-1835,1730,-2590),(2690,-635,-2330),(1570,3110,965)),4,0,88⟩
/-- Rotation entry 2912 in the panel certificates modulo 241. -/
noncomputable def e241x2912 : Entry :=
  ⟨((-3410,1190,155),(-1195,-3410,-110),(110,-155,3610)),4,0,106⟩
/-- Rotation entry 2913 in the panel certificates modulo 241. -/
noncomputable def e241x2913 : Entry :=
  ⟨((-2590,2485,430),(-2170,-2510,1435),(-1285,-770,-3290)),4,0,107⟩
/-- Rotation entry 2914 in the panel certificates modulo 241. -/
noncomputable def e241x2914 : Entry :=
  ⟨((-3010,1870,715),(-1870,-2165,-2210),(-715,-2210,2770)),4,0,116⟩
/-- Rotation entry 2915 in the panel certificates modulo 241. -/
noncomputable def e241x2915 : Entry :=
  ⟨((2885,190,2170),(-1570,-2315,2290),(-1510,2770,1765)),4,0,119⟩
/-- Rotation entry 2916 in the panel certificates modulo 241. -/
noncomputable def e241x2916 : Entry :=
  ⟨((-475,3550,490),(-1510,250,-3275),(-3250,-635,1450)),4,0,120⟩
/-- Rotation entry 2917 in the panel certificates modulo 241. -/
noncomputable def e241x2917 : Entry := ⟨((2290,2795,110),(2645,-2210,1090),(-910,610,3445)),4,0,123⟩
/-- Rotation entry 2918 in the panel certificates modulo 241. -/
noncomputable def e241x2918 : Entry :=
  ⟨((910,2390,2555),(-245,-2590,2510),(3490,-805,-490)),4,0,124⟩
/-- Rotation entry 2919 in the panel certificates modulo 241. -/
noncomputable def e241x2919 : Entry :=
  ⟨((1510,2330,2315),(2470,-2485,890),(-2165,-1210,2630)),4,0,130⟩
/-- Rotation entry 2920 in the panel certificates modulo 241. -/
noncomputable def e241x2920 : Entry :=
  ⟨((-475,490,3550),(-1510,-3275,250),(-3250,1450,-635)),4,0,135⟩
/-- Rotation entry 2921 in the panel certificates modulo 241. -/
noncomputable def e241x2921 : Entry :=
  ⟨((-3010,715,1870),(-1870,-2210,-2165),(-715,2770,-2210)),4,0,138⟩
/-- Rotation entry 2922 in the panel certificates modulo 241. -/
noncomputable def e241x2922 : Entry :=
  ⟨((910,2555,2390),(-245,2510,-2590),(3490,-490,-805)),4,0,139⟩
/-- Rotation entry 2923 in the panel certificates modulo 241. -/
noncomputable def e241x2923 : Entry :=
  ⟨((-610,3115,-1730),(-2830,-1490,-1685),(2165,-1070,-2690)),4,0,143⟩
/-- Rotation entry 2924 in the panel certificates modulo 241. -/
noncomputable def e241x2924 : Entry :=
  ⟨((-3410,155,1190),(-1195,-110,-3410),(110,3610,-155)),4,0,152⟩
/-- Rotation entry 2925 in the panel certificates modulo 241. -/
noncomputable def e241x2925 : Entry :=
  ⟨((190,2885,-2170),(2770,-1510,-1765),(2315,1570,2290)),4,0,154⟩
/-- Rotation entry 2926 in the panel certificates modulo 241. -/
noncomputable def e241x2926 : Entry :=
  ⟨((-2170,1435,-2510),(-2590,430,2485),(1285,3290,770)),4,0,157⟩
/-- Rotation entry 2927 in the panel certificates modulo 241. -/
noncomputable def e241x2927 : Entry :=
  ⟨((-2885,-790,2030),(1930,635,2990),(-1010,3470,-85)),4,0,159⟩
/-- Rotation entry 2928 in the panel certificates modulo 241. -/
noncomputable def e241x2928 : Entry :=
  ⟨((-2330,2315,-1510),(-1210,-2630,-2165),(2485,890,-2470)),4,0,162⟩
/-- Rotation entry 2929 in the panel certificates modulo 241. -/
noncomputable def e241x2929 : Entry :=
  ⟨((1570,965,3110),(-1835,-2590,1730),(-2690,2330,635)),4,0,171⟩
/-- Rotation entry 2930 in the panel certificates modulo 241. -/
noncomputable def e241x2930 : Entry :=
  ⟨((2795,2290,-110),(610,-910,-3445),(-2210,2645,-1090)),4,0,174⟩
/-- Rotation entry 2931 in the panel certificates modulo 241. -/
noncomputable def e241x2931 : Entry := ⟨((-875,2450,2510),(3490,350,875),(-350,-2635,2450)),4,0,180⟩
/-- Rotation entry 2932 in the panel certificates modulo 241. -/
noncomputable def e241x2932 : Entry :=
  ⟨((910,2645,-2290),(-610,-2210,-2795),(-3445,1090,-110)),4,0,187⟩
/-- Rotation entry 2933 in the panel certificates modulo 241. -/
noncomputable def e241x2933 : Entry := ⟨((245,910,3490),(2510,-2555,490),(-2590,-2390,805)),4,0,194⟩
/-- Rotation entry 2934 in the panel certificates modulo 241. -/
noncomputable def e241x2934 : Entry := ⟨((245,3490,910),(2510,490,-2555),(-2590,805,-2390)),4,0,205⟩
/-- Rotation entry 2935 in the panel certificates modulo 241. -/
noncomputable def e241x2935 : Entry :=
  ⟨((2245,890,2690),(1490,-3290,-155),(-2410,-1205,2410)),4,0,207⟩
/-- Rotation entry 2936 in the panel certificates modulo 241. -/
noncomputable def e241x2936 : Entry := ⟨((610,2795,2210),(910,-2290,2645),(3445,110,-1090)),4,0,208⟩
/-- Rotation entry 2937 in the panel certificates modulo 241. -/
noncomputable def e241x2937 : Entry := ⟨((965,610,3430),(3470,-485,-890),(-310,-3530,715)),4,0,217⟩
/-- Rotation entry 2938 in the panel certificates modulo 241. -/
noncomputable def e241x2938 : Entry := ⟨((-485,3470,890),(610,965,-3430),(-3530,-310,-715)),4,0,218⟩
/-- Rotation entry 2939 in the panel certificates modulo 241. -/
noncomputable def e241x2939 : Entry :=
  ⟨((3115,1490,1070),(610,-2830,2165),(-1730,1685,2690)),4,0,221⟩
/-- Rotation entry 2940 in the panel certificates modulo 241. -/
noncomputable def e241x2940 : Entry := ⟨((-485,890,3470),(610,-3430,965),(-3530,-715,-310)),4,0,224⟩
/-- Rotation entry 2941 in the panel certificates modulo 241. -/
noncomputable def e241x2941 : Entry :=
  ⟨((-1925,2990,650),(-650,-1150,3365),(-2990,-1675,-1150)),4,0,226⟩
/-- Rotation entry 2942 in the panel certificates modulo 241. -/
noncomputable def e241x2942 : Entry :=
  ⟨((3115,1070,1490),(610,2165,-2830),(-1730,2690,1685)),4,0,227⟩
/-- Rotation entry 2943 in the panel certificates modulo 241. -/
noncomputable def e241x2943 : Entry :=
  ⟨((1150,3365,650),(1675,-1150,2990),(2990,-650,-1925)),4,0,229⟩
/-- Rotation entry 2944 in the panel certificates modulo 241. -/
noncomputable def e241x2944 : Entry := ⟨((965,3430,610),(3470,-890,-485),(-310,715,-3530)),4,0,230⟩
/-- Rotation entry 2945 in the panel certificates modulo 241. -/
noncomputable def e241x2945 : Entry := ⟨((1080,2892,1881),(3135,0,-1800),(-1440,2169,-2508)),0,5,3⟩
/-- Rotation entry 2946 in the panel certificates modulo 241. -/
noncomputable def e241x2946 : Entry := ⟨((-3375,516,1188),(300,3537,-684),(1260,540,3345)),0,5,6⟩
/-- Rotation entry 2947 in the panel certificates modulo 241. -/
noncomputable def e241x2947 : Entry :=
  ⟨((-2520,2352,-1089),(2265,1260,-2520),(-1260,-2439,-2352)),0,5,8⟩
/-- Rotation entry 2948 in the panel certificates modulo 241. -/
noncomputable def e241x2948 : Entry :=
  ⟨((-2265,1260,-2520),(2520,2352,-1089),(-1260,2439,2352)),0,5,9⟩
/-- Rotation entry 2949 in the panel certificates modulo 241. -/
noncomputable def e241x2949 : Entry := ⟨((-300,3537,-684),(3375,516,1188),(1260,-540,-3345)),0,5,11⟩
/-- Rotation entry 2950 in the panel certificates modulo 241. -/
noncomputable def e241x2950 : Entry := ⟨((3600,-36,327),(240,2745,-2340),(-225,2352,2736)),0,5,117⟩
/-- Rotation entry 2951 in the panel certificates modulo 241. -/
noncomputable def e241x2951 : Entry :=
  ⟨((-3135,1728,504),(-1440,-3015,1380),(-1080,-996,-3303)),0,5,153⟩
/-- Rotation entry 2952 in the panel certificates modulo 241. -/
noncomputable def e241x2952 : Entry := ⟨((-3540,495,-540),(495,-348,-3564),(540,3564,-273)),0,5,178⟩
/-- Rotation entry 2953 in the panel certificates modulo 241. -/
noncomputable def e241x2953 : Entry :=
  ⟨((-300,2052,2961),(2700,-1839,1548),(-2385,-2340,1380)),0,5,185⟩
/-- Rotation entry 2954 in the panel certificates modulo 241. -/
noncomputable def e241x2954 : Entry :=
  ⟨((495,1692,3156),(1860,-2844,1233),(3060,1455,-1260)),0,5,216⟩
/-- Rotation entry 2955 in the panel certificates modulo 241. -/
noncomputable def e241x2955 : Entry := ⟨((3375,996,828),(300,1647,-3204),(-1260,3060,1455)),0,5,225⟩
/-- Rotation entry 2956 in the panel certificates modulo 241. -/
noncomputable def e241x2956 : Entry :=
  ⟨((2315,2290,1570),(1510,677,-3214),(-2330,2714,-523)),4,5,104⟩
/-- Rotation entry 2957 in the panel certificates modulo 241. -/
noncomputable def e241x2957 : Entry :=
  ⟨((-2265,1260,-2520),(-1260,-3345,-540),(-2520,540,2535)),0,0,9⟩
/-- Rotation entry 2958 in the panel certificates modulo 241. -/
noncomputable def e241x2958 : Entry :=
  ⟨((-3240,-300,-1575),(-300,-3375,1260),(-1575,1260,3000)),0,0,80⟩
/-- Rotation entry 2959 in the panel certificates modulo 241. -/
noncomputable def e241x2959 : Entry := ⟨((-135,3540,720),(1920,-540,3015),(-3060,-495,1860)),0,0,90⟩
/-- Rotation entry 2960 in the panel certificates modulo 241. -/
noncomputable def e241x2960 : Entry :=
  ⟨((-1980,1860,2385),(3015,1440,1380),(240,-2745,2340)),0,0,120⟩
/-- Rotation entry 2961 in the panel certificates modulo 241. -/
noncomputable def e241x2961 : Entry :=
  ⟨((-300,3240,-1575),(1260,1575,3000),(-3375,300,1260)),0,0,131⟩
/-- Rotation entry 2962 in the panel certificates modulo 241. -/
noncomputable def e241x2962 : Entry :=
  ⟨((-1860,2385,-1980),(-2745,-2340,-240),(1440,-1380,-3015)),0,0,152⟩
/-- Rotation entry 2963 in the panel certificates modulo 241. -/
noncomputable def e241x2963 : Entry :=
  ⟨((-3240,-1575,-300),(-300,1260,-3375),(-1575,3000,1260)),0,0,162⟩
/-- Rotation entry 2964 in the panel certificates modulo 241. -/
noncomputable def e241x2964 : Entry := ⟨((-495,3540,-540),(1860,720,3015),(3060,135,-1920)),0,0,169⟩
/-- Rotation entry 2965 in the panel certificates modulo 241. -/
noncomputable def e241x2965 : Entry :=
  ⟨((-3060,1455,-1260),(-720,-3060,-1785),(1785,1260,-2880)),0,0,221⟩
/-- Rotation entry 2966 in the panel certificates modulo 241. -/
noncomputable def e241x2966 : Entry :=
  ⟨((1510,2885,1570),(2770,-190,-2315),(1765,-2170,2290)),3,0,6⟩
/-- Rotation entry 2967 in the panel certificates modulo 241. -/
noncomputable def e241x2967 : Entry :=
  ⟨((-1510,1570,2885),(-2770,-2315,-190),(-1765,2290,-2170)),3,0,8⟩
/-- Rotation entry 2968 in the panel certificates modulo 241. -/
noncomputable def e241x2968 : Entry :=
  ⟨((-1370,1685,2890),(3310,230,1435),(-485,-3190,1630)),3,0,13⟩
/-- Rotation entry 2969 in the panel certificates modulo 241. -/
noncomputable def e241x2969 : Entry :=
  ⟨((-2590,2170,-1285),(-2485,-2510,770),(-430,1435,3290)),3,0,25⟩
/-- Rotation entry 2970 in the panel certificates modulo 241. -/
noncomputable def e241x2970 : Entry :=
  ⟨((1010,2725,2150),(-1150,-1850,2885),(3275,-1490,350)),3,0,27⟩
/-- Rotation entry 2971 in the panel certificates modulo 241. -/
noncomputable def e241x2971 : Entry := ⟨((190,3605,190),(3610,-190,-5),(-5,-190,3610)),3,0,45⟩
/-- Rotation entry 2972 in the panel certificates modulo 241. -/
noncomputable def e241x2972 : Entry :=
  ⟨((1630,485,3190),(1435,-3310,-230),(-2890,-1370,1685)),3,0,46⟩
/-- Rotation entry 2973 in the panel certificates modulo 241. -/
noncomputable def e241x2973 : Entry :=
  ⟨((-1490,3275,-350),(2725,1010,-2150),(-1850,-1150,-2885)),3,0,52⟩
/-- Rotation entry 2974 in the panel certificates modulo 241. -/
noncomputable def e241x2974 : Entry :=
  ⟨((1595,3190,590),(-1210,1195,-3190),(3010,-1210,-1595)),3,0,60⟩
/-- Rotation entry 2975 in the panel certificates modulo 241. -/
noncomputable def e241x2975 : Entry :=
  ⟨((-1765,1510,-2770),(2290,-1570,-2315),(2170,2885,190)),3,0,70⟩
/-- Rotation entry 2976 in the panel certificates modulo 241. -/
noncomputable def e241x2976 : Entry := ⟨((-715,3430,890),(3530,610,485),(-310,-965,3470)),3,0,71⟩
/-- Rotation entry 2977 in the panel certificates modulo 241. -/
noncomputable def e241x2977 : Entry :=
  ⟨((-1730,-610,3115),(-2690,2165,-1070),(1685,2830,1490)),3,0,72⟩
/-- Rotation entry 2978 in the panel certificates modulo 241. -/
noncomputable def e241x2978 : Entry :=
  ⟨((-1835,2870,1210),(-3110,-1765,-530),(-170,1310,-3365)),3,0,77⟩
/-- Rotation entry 2979 in the panel certificates modulo 241. -/
noncomputable def e241x2979 : Entry :=
  ⟨((-2030,2990,85),(-2885,-1930,-1010),(790,635,-3470)),3,0,84⟩
/-- Rotation entry 2980 in the panel certificates modulo 241. -/
noncomputable def e241x2980 : Entry := ⟨((2390,910,2555),(805,-3490,490),(-2590,-245,2510)),3,0,87⟩
/-- Rotation entry 2981 in the panel certificates modulo 241. -/
noncomputable def e241x2981 : Entry :=
  ⟨((-805,-890,3410),(-3310,-1010,-1045),(-1210,3355,590)),3,0,104⟩
/-- Rotation entry 2982 in the panel certificates modulo 241. -/
noncomputable def e241x2982 : Entry :=
  ⟨((635,3250,-1450),(-3550,475,-490),(-250,1510,3275)),3,0,107⟩
/-- Rotation entry 2983 in the panel certificates modulo 241. -/
noncomputable def e241x2983 : Entry := ⟨((-3430,-890,-715),(610,485,-3530),(-965,3470,310)),3,0,119⟩
/-- Rotation entry 2984 in the panel certificates modulo 241. -/
noncomputable def e241x2984 : Entry :=
  ⟨((590,3355,-1210),(-1045,-1010,-3310),(3410,-890,-805)),3,0,126⟩
/-- Rotation entry 2985 in the panel certificates modulo 241. -/
noncomputable def e241x2985 : Entry :=
  ⟨((-155,110,3610),(1190,-3410,155),(-3410,-1195,-110)),3,0,143⟩
/-- Rotation entry 2986 in the panel certificates modulo 241. -/
noncomputable def e241x2986 : Entry :=
  ⟨((-1285,-770,3290),(2590,-2485,430),(2170,2510,1435)),3,0,153⟩
/-- Rotation entry 2987 in the panel certificates modulo 241. -/
noncomputable def e241x2987 : Entry := ⟨((485,610,3530),(-3470,965,310),(890,3430,-715)),3,0,154⟩
/-- Rotation entry 2988 in the panel certificates modulo 241. -/
noncomputable def e241x2988 : Entry :=
  ⟨((-1070,2690,-2165),(1490,-1685,-2830),(3115,1730,610)),3,0,157⟩
/-- Rotation entry 2989 in the panel certificates modulo 241. -/
noncomputable def e241x2989 : Entry :=
  ⟨((2330,1510,2315),(2485,-2470,-890),(1210,2165,-2630)),3,0,161⟩
/-- Rotation entry 2990 in the panel certificates modulo 241. -/
noncomputable def e241x2990 : Entry :=
  ⟨((1150,3275,-1010),(-2885,350,-2150),(-1850,1490,2725)),3,0,163⟩
/-- Rotation entry 2991 in the panel certificates modulo 241. -/
noncomputable def e241x2991 : Entry :=
  ⟨((1570,3110,-965),(1835,-1730,-2590),(-2690,635,-2330)),3,0,174⟩
/-- Rotation entry 2992 in the panel certificates modulo 241. -/
noncomputable def e241x2992 : Entry :=
  ⟨((-610,3445,-910),(2795,-110,-2290),(2210,1090,2645)),3,0,178⟩
/-- Rotation entry 2993 in the panel certificates modulo 241. -/
noncomputable def e241x2993 : Entry := ⟨((715,890,3430),(-3530,485,610),(310,3470,-965)),3,0,180⟩
/-- Rotation entry 2994 in the panel certificates modulo 241. -/
noncomputable def e241x2994 : Entry :=
  ⟨((-790,2590,-2395),(1090,-2155,-2690),(-3355,-1310,-310)),3,0,187⟩
/-- Rotation entry 2995 in the panel certificates modulo 241. -/
noncomputable def e241x2995 : Entry :=
  ⟨((-2590,2395,-790),(-2155,-2690,-1090),(1310,310,-3355)),3,0,207⟩
/-- Rotation entry 2996 in the panel certificates modulo 241. -/
noncomputable def e241x2996 : Entry :=
  ⟨((-155,3290,-1490),(2410,1205,2410),(-2690,890,2245)),3,0,208⟩
/-- Rotation entry 2997 in the panel certificates modulo 241. -/
noncomputable def e241x2997 : Entry :=
  ⟨((1310,2590,-2155),(-3355,790,-1090),(-310,2395,2690)),3,0,224⟩
/-- Rotation entry 2998 in the panel certificates modulo 241. -/
noncomputable def e241x2998 : Entry :=
  ⟨((-3470,485,-890),(-310,-3530,-715),(-965,-610,3430)),3,0,227⟩
/-- Rotation entry 2999 in the panel certificates modulo 241. -/
noncomputable def e241x2999 : Entry :=
  ⟨((-2690,1685,-1730),(1070,-1490,-3115),(-2165,-2830,610)),3,0,229⟩
/-- Rotation entry 3000 in the panel certificates modulo 241. -/
noncomputable def e241x3000 : Entry :=
  ⟨((1150,2990,1675),(-650,1925,-2990),(-3365,650,1150)),3,0,233⟩
/-- Rotation entry 3001 in the panel certificates modulo 241. -/
noncomputable def e241x3001 : Entry := ⟨((-3610,-170,85),(85,-2890,-2170),(-170,2165,-2890)),4,0,6⟩
/-- Rotation entry 3002 in the panel certificates modulo 241. -/
noncomputable def e241x3002 : Entry :=
  ⟨((-3310,805,1210),(1010,-890,3355),(-1045,-3410,-590)),4,0,27⟩
/-- Rotation entry 3003 in the panel certificates modulo 241. -/
noncomputable def e241x3003 : Entry := ⟨((-3610,190,-5),(5,190,3610),(190,3605,-190)),4,0,46⟩
/-- Rotation entry 3004 in the panel certificates modulo 241. -/
noncomputable def e241x3004 : Entry :=
  ⟨((-965,-310,3470),(-610,-3530,-485),(-3430,715,-890)),4,0,126⟩
/-- Rotation entry 3005 in the panel certificates modulo 241. -/
noncomputable def e241x3005 : Entry :=
  ⟨((-475,490,3550),(1510,3275,-250),(-3250,1450,-635)),4,0,135⟩
/-- Rotation entry 3006 in the panel certificates modulo 241. -/
noncomputable def e241x3006 : Entry := ⟨((-245,2510,-2590),(910,2555,2390),(-3490,490,805)),4,0,139⟩
/-- Rotation entry 3007 in the panel certificates modulo 241. -/
noncomputable def e241x3007 : Entry :=
  ⟨((-3550,475,490),(-250,1510,-3275),(-635,-3250,-1450)),4,0,153⟩
/-- Rotation entry 3008 in the panel certificates modulo 241. -/
noncomputable def e241x3008 : Entry :=
  ⟨((-1435,1630,2890),(-3310,-485,-1370),(-230,-3190,1685)),4,0,161⟩
/-- Rotation entry 3009 in the panel certificates modulo 241. -/
noncomputable def e241x3009 : Entry :=
  ⟨((-490,805,3490),(-2510,-2590,245),(-2555,2390,-910)),4,0,163⟩
/-- Rotation entry 3010 in the panel certificates modulo 241. -/
noncomputable def e241x3010 : Entry :=
  ⟨((2245,2690,890),(1490,-155,-3290),(-2410,2410,-1205)),4,0,193⟩
/-- Rotation entry 3011 in the panel certificates modulo 241. -/
noncomputable def e241x3011 : Entry := ⟨((-890,3470,485),(-3430,-965,610),(-715,310,-3530)),4,0,233⟩
/-- Rotation entry 3012 in the panel certificates modulo 241. -/
noncomputable def e241x3012 : Entry :=
  ⟨((-2385,2676,468),(-1380,-657,-3276),(2340,2340,-1455)),0,5,38⟩
/-- Rotation entry 3013 in the panel certificates modulo 241. -/
noncomputable def e241x3013 : Entry :=
  ⟨((-1440,3240,-705),(-2745,-1596,-1728),(-1860,-153,3096)),0,5,53⟩
/-- Rotation entry 3014 in the panel certificates modulo 241. -/
noncomputable def e241x3014 : Entry :=
  ⟨((-2535,-1224,2268),(2340,240,2745),(-1080,3393,624)),0,5,72⟩
/-- Rotation entry 3015 in the panel certificates modulo 241. -/
noncomputable def e241x3015 : Entry :=
  ⟨((-2400,1512,2241),(2700,1191,2088),(-135,-3060,1920)),0,5,84⟩
/-- Rotation entry 3016 in the panel certificates modulo 241. -/
noncomputable def e241x3016 : Entry := ⟨((225,3024,-1968),(3600,-57,324),(240,-1980,-3015)),0,5,104⟩
/-- Rotation entry 3017 in the panel certificates modulo 241. -/
noncomputable def e241x3017 : Entry :=
  ⟨((2385,2508,1044),(-1980,2556,-1617),(-1860,495,3060)),0,5,116⟩
/-- Rotation entry 3018 in the panel certificates modulo 241. -/
noncomputable def e241x3018 : Entry :=
  ⟨((-540,3540,495),(-3345,-324,-1332),(-1260,-657,3324)),0,5,123⟩
/-- Rotation entry 3019 in the panel certificates modulo 241. -/
noncomputable def e241x3019 : Entry :=
  ⟨((1980,1617,2556),(2385,1044,-2508),(1860,-3060,495)),0,5,124⟩
/-- Rotation entry 3020 in the panel certificates modulo 241. -/
noncomputable def e241x3020 : Entry :=
  ⟨((3015,1920,-540),(-1920,2529,-1728),(-540,1728,3129)),0,5,138⟩
/-- Rotation entry 3021 in the panel certificates modulo 241. -/
noncomputable def e241x3021 : Entry :=
  ⟨((3015,540,1920),(-540,-3129,1728),(-1920,1728,2529)),0,5,139⟩
/-- Rotation entry 3022 in the panel certificates modulo 241. -/
noncomputable def e241x3022 : Entry :=
  ⟨((-3240,1575,300),(-705,-792,-3456),(-1440,-3156,1017)),0,5,159⟩
/-- Rotation entry 3023 in the panel certificates modulo 241. -/
noncomputable def e241x3023 : Entry :=
  ⟨((-540,3564,-273),(-3540,-495,540),(-495,-348,-3564)),0,5,171⟩
/-- Rotation entry 3024 in the panel certificates modulo 241. -/
noncomputable def e241x3024 : Entry :=
  ⟨((135,2400,-2700),(1920,2241,2088),(-3060,1512,1191)),0,5,193⟩
/-- Rotation entry 3025 in the panel certificates modulo 241. -/
noncomputable def e241x3025 : Entry := ⟨((-3540,729,72),(-135,-300,-3600),(-720,-3528,321)),0,5,205⟩
/-- Rotation entry 3026 in the panel certificates modulo 241. -/
noncomputable def e241x3026 : Entry :=
  ⟨((1785,2880,-1260),(1260,672,3321),(-2880,2079,672)),0,5,226⟩
/-- Rotation entry 3027 in the panel certificates modulo 241. -/
noncomputable def e241x3027 : Entry :=
  ⟨((-1785,1260,2880),(2880,-672,2079),(1260,3321,-672)),0,5,230⟩
/-- Rotation entry 3028 in the panel certificates modulo 241. -/
noncomputable def e241x3028 : Entry :=
  ⟨((1435,3038,1334),(3310,-1210,-805),(-230,1541,-3262)),4,5,25⟩
/-- Rotation entry 3029 in the panel certificates modulo 241. -/
noncomputable def e241x3029 : Entry := ⟨((-1920,3015,540),(3060,1860,495),(-135,-720,3540)),0,0,86⟩
/-- Rotation entry 3030 in the panel certificates modulo 241. -/
noncomputable def e241x3030 : Entry :=
  ⟨((1860,720,3015),(-495,3540,-540),(-3060,-135,1920)),0,0,169⟩
/-- Rotation entry 3031 in the panel certificates modulo 241. -/
noncomputable def e241x3031 : Entry :=
  ⟨((2885,2170,190),(-1570,2290,-2315),(-1510,1765,2770)),4,0,149⟩
/-- Rotation entry 3032 in the panel certificates modulo 241. -/
noncomputable def e241x3032 : Entry := ⟨((3240,705,1440),(300,-3456,1017),(-1575,792,3156)),0,5,25⟩
/-- Rotation entry 3033 in the panel certificates modulo 241. -/
noncomputable def e241x3033 : Entry := ⟨((240,2340,2745),(3600,-327,-36),(-225,-2736,2352)),0,5,125⟩
/-- Rotation entry 3034 in the panel certificates modulo 241. -/
noncomputable def e241x3034 : Entry :=
  ⟨((-2170,1435,-2510),(2590,-430,-2485),(1285,3290,770)),4,0,157⟩
/-- Rotation entry 3035 in the panel certificates modulo 241. -/
noncomputable def e241x3035 : Entry := ⟨((610,2210,2795),(910,2645,-2290),(3445,-1090,110)),4,0,187⟩
/-- Rotation entry 3036 in the panel certificates modulo 241. -/
noncomputable def e241x3036 : Entry :=
  ⟨((1675,-1150,2990),(1150,3365,650),(-2990,650,1925)),4,0,229⟩
/-- Rotation entry 3037 in the panel certificates modulo 241. -/
noncomputable def e241x3037 : Entry := ⟨((-1080,-1881,2892),(3135,-1800,0),(1440,2508,2169)),0,5,4⟩
/-- Rotation entry 3038 in the panel certificates modulo 241. -/
noncomputable def e241x3038 : Entry :=
  ⟨((-2385,-2340,1380),(2700,-1839,1548),(-300,2052,2961)),0,5,185⟩
/-- Rotation entry 3039 in the panel certificates modulo 241. -/
noncomputable def e241x3039 : Entry := ⟨((-3445,-806,742),(610,-3445,-910),(910,-742,3419)),4,5,84⟩
/-- Rotation entry 3040 in the panel certificates modulo 241. -/
noncomputable def e241x3040 : Entry := ⟨((2410,2410,-1205),(2651,-2410,482),(482,1205,3374)),1,3,0⟩
/-- Rotation entry 3041 in the panel certificates modulo 241. -/
noncomputable def e241x3041 : Entry :=
  ⟨((-1205,2410,-2410),(-3374,-1205,482),(482,-2410,-2651)),2,3,0⟩
/-- Rotation entry 3042 in the panel certificates modulo 241. -/
noncomputable def e241x3042 : Entry := ⟨((2651,2410,482),(2410,-2410,-1205),(482,-1205,3374)),3,3,0⟩
/-- Rotation entry 3043 in the panel certificates modulo 241. -/
noncomputable def e241x3043 : Entry :=
  ⟨((-3374,1205,482),(-482,-2410,2651),(-1205,-2410,-2410)),4,3,0⟩
/-- Rotation entry 3044 in the panel certificates modulo 241. -/
noncomputable def e241x3044 : Entry :=
  ⟨((2410,2651,-482),(-1205,482,-3374),(2410,-2410,-1205)),3,5,0⟩
/-- Rotation entry 3045 in the panel certificates modulo 241. -/
noncomputable def e241x3045 : Entry := ⟨((1010,3355,890),(-1045,-590,3410),(3310,-1210,805)),3,0,26⟩
/-- Rotation entry 3046 in the panel certificates modulo 241. -/
noncomputable def e241x3046 : Entry :=
  ⟨((-2690,2165,-1070),(-1730,-610,3115),(-1685,-2830,-1490)),3,0,72⟩
/-- Rotation entry 3047 in the panel certificates modulo 241. -/
noncomputable def e241x3047 : Entry := ⟨((-3365,530,1210),(170,-3110,1835),(1310,1765,2870)),3,0,86⟩
/-- Rotation entry 3048 in the panel certificates modulo 241. -/
noncomputable def e241x3048 : Entry :=
  ⟨((-1570,2290,2315),(-1510,1765,-2770),(-2885,-2170,190)),3,0,111⟩
/-- Rotation entry 3049 in the panel certificates modulo 241. -/
noncomputable def e241x3049 : Entry := ⟨((2450,2635,350),(875,-350,-3490),(2510,-2450,875)),3,0,118⟩
/-- Rotation entry 3050 in the panel certificates modulo 241. -/
noncomputable def e241x3050 : Entry :=
  ⟨((3115,1730,610),(1490,-1685,-2830),(-1070,2690,-2165)),3,0,157⟩
/-- Rotation entry 3051 in the panel certificates modulo 241. -/
noncomputable def e241x3051 : Entry :=
  ⟨((1210,2165,-2630),(2485,-2470,-890),(2330,1510,2315)),3,0,161⟩
/-- Rotation entry 3052 in the panel certificates modulo 241. -/
noncomputable def e241x3052 : Entry :=
  ⟨((2165,1870,2210),(1870,-3010,715),(2210,715,-2770)),3,0,167⟩
/-- Rotation entry 3053 in the panel certificates modulo 241. -/
noncomputable def e241x3053 : Entry := ⟨((3445,110,1090),(610,2795,-2210),(-910,2290,2645)),3,0,190⟩
/-- Rotation entry 3054 in the panel certificates modulo 241. -/
noncomputable def e241x3054 : Entry := ⟨((-2590,805,2390),(2510,490,2555),(245,3490,-910)),3,0,191⟩
/-- Rotation entry 3055 in the panel certificates modulo 241. -/
noncomputable def e241x3055 : Entry :=
  ⟨((-155,3290,-1490),(2410,1205,2410),(2690,-890,-2245)),3,0,208⟩
/-- Rotation entry 3056 in the panel certificates modulo 241. -/
noncomputable def e241x3056 : Entry :=
  ⟨((-1440,2169,-2508),(-1080,-2892,-1881),(3135,0,-1800)),0,5,3⟩
/-- Rotation entry 3057 in the panel certificates modulo 241. -/
noncomputable def e241x3057 : Entry :=
  ⟨((-540,999,3432),(2535,-2340,1080),(-2520,-2568,351)),0,5,36⟩
/-- Rotation entry 3058 in the panel certificates modulo 241. -/
noncomputable def e241x3058 : Entry := ⟨((240,2745,-2340),(225,-2352,-2736),(3600,-36,327)),0,5,117⟩
/-- Rotation entry 3059 in the panel certificates modulo 241. -/
noncomputable def e241x3059 : Entry :=
  ⟨((-1205,482,-3374),(2410,2651,-482),(-2410,2410,1205)),3,5,0⟩
/-- Rotation entry 3060 in the panel certificates modulo 241. -/
noncomputable def e241x3060 : Entry := ⟨((-2892,0,2169),(-2169,0,-2892),(0,-3615,0)),0,2,0⟩
/-- Rotation entry 3061 in the panel certificates modulo 241. -/
noncomputable def e241x3061 : Entry := ⟨((0,0,3615),(3135,1800,0),(-1800,3135,0)),0,0,1⟩
/-- Rotation entry 3062 in the panel certificates modulo 241. -/
noncomputable def e241x3062 : Entry :=
  ⟨((-2265,-2520,1260),(-1260,-540,-3345),(-2520,2535,540)),0,0,6⟩
/-- Rotation entry 3063 in the panel certificates modulo 241. -/
noncomputable def e241x3063 : Entry :=
  ⟨((-705,1440,3240),(1440,3135,-1080),(3240,-1080,1185)),0,0,22⟩
/-- Rotation entry 3064 in the panel certificates modulo 241. -/
noncomputable def e241x3064 : Entry :=
  ⟨((1260,1575,3000),(-300,3240,-1575),(3375,-300,-1260)),0,0,131⟩
/-- Rotation entry 3065 in the panel certificates modulo 241. -/
noncomputable def e241x3065 : Entry :=
  ⟨((-1980,2385,1860),(3015,1380,1440),(240,2340,-2745)),0,0,135⟩
/-- Rotation entry 3066 in the panel certificates modulo 241. -/
noncomputable def e241x3066 : Entry :=
  ⟨((-1440,-3015,1380),(2745,-240,2340),(-1860,1980,2385)),0,0,153⟩
/-- Rotation entry 3067 in the panel certificates modulo 241. -/
noncomputable def e241x3067 : Entry :=
  ⟨((-720,-1860,3015),(-135,-3060,-1920),(-3540,495,-540)),0,0,178⟩
/-- Rotation entry 3068 in the panel certificates modulo 241. -/
noncomputable def e241x3068 : Entry :=
  ⟨((1570,3110,965),(-1835,1730,-2590),(-2690,635,2330)),4,0,88⟩
/-- Rotation entry 3069 in the panel certificates modulo 241. -/
noncomputable def e241x3069 : Entry :=
  ⟨((1510,2315,2330),(-2470,-890,2485),(-2165,2630,-1210)),4,0,132⟩
/-- Rotation entry 3070 in the panel certificates modulo 241. -/
noncomputable def e241x3070 : Entry := ⟨((2290,110,2795),(2645,1090,-2210),(-910,3445,610)),4,0,145⟩
/-- Rotation entry 3071 in the panel certificates modulo 241. -/
noncomputable def e241x3071 : Entry :=
  ⟨((-2590,430,2485),(-2170,1435,-2510),(-1285,-3290,-770)),4,0,157⟩
/-- Rotation entry 3072 in the panel certificates modulo 241. -/
noncomputable def e241x3072 : Entry :=
  ⟨((-3355,1210,-590),(1010,3310,1045),(-890,-805,3410)),4,0,185⟩
/-- Rotation entry 3073 in the panel certificates modulo 241. -/
noncomputable def e241x3073 : Entry :=
  ⟨((-3015,1440,-1380),(-1380,-3312,-441),(-1440,159,3312)),0,5,143⟩
/-- Rotation entry 3074 in the panel certificates modulo 241. -/
noncomputable def e241x3074 : Entry :=
  ⟨((-2340,1380,-2385),(-1455,-3276,-468),(-2340,657,2676)),0,5,154⟩
/-- Rotation entry 3075 in the panel certificates modulo 241. -/
noncomputable def e241x3075 : Entry := ⟨((495,3564,-348),(3540,-540,-495),(540,273,3564)),0,5,174⟩
/-- Rotation entry 3076 in the panel certificates modulo 241. -/
noncomputable def e241x3076 : Entry :=
  ⟨((720,408,3519),(-1785,-3060,720),(3060,-1881,-408)),0,5,222⟩
/-- Rotation entry 3077 in the panel certificates modulo 241. -/
noncomputable def e241x3077 : Entry := ⟨((2485,770,2510),(-2330,-946,2597),(-1210,3403,154)),4,5,29⟩
/-- Rotation entry 3078 in the panel certificates modulo 241. -/
noncomputable def e241x3078 : Entry :=
  ⟨((-310,2395,-2690),(3355,-790,-1090),(1310,2590,2155)),4,0,222⟩
/-- Rotation entry 3079 in the panel certificates modulo 241. -/
noncomputable def e241x3079 : Entry :=
  ⟨((-1980,240,3015),(1860,-2745,1440),(2385,2340,1380)),0,0,67⟩
/-- Rotation entry 3080 in the panel certificates modulo 241. -/
noncomputable def e241x3080 : Entry :=
  ⟨((-3540,135,720),(540,-1920,3015),(-495,-3060,-1860)),0,0,163⟩
/-- Rotation entry 3081 in the panel certificates modulo 241. -/
noncomputable def e241x3081 : Entry :=
  ⟨((-1980,3015,240),(1860,1440,-2745),(2385,1380,2340)),0,0,184⟩
/-- Rotation entry 3082 in the panel certificates modulo 241. -/
noncomputable def e241x3082 : Entry :=
  ⟨((-3060,-1260,-1455),(720,1785,-3060),(-1785,2880,1260)),0,0,217⟩
/-- Rotation entry 3083 in the panel certificates modulo 241. -/
noncomputable def e241x3083 : Entry :=
  ⟨((-3060,-1260,1455),(-720,-1785,-3060),(1785,-2880,1260)),0,0,227⟩
/-- Rotation entry 3084 in the panel certificates modulo 241. -/
noncomputable def e241x3084 : Entry := ⟨((-3610,-5,190),(5,3610,190),(190,-190,3605)),4,0,44⟩
/-- Rotation entry 3085 in the panel certificates modulo 241. -/
noncomputable def e241x3085 : Entry :=
  ⟨((-85,3610,-170),(2170,-85,-2890),(-2890,-170,-2165)),4,0,63⟩
/-- Rotation entry 3086 in the panel certificates modulo 241. -/
noncomputable def e241x3086 : Entry :=
  ⟨((-2630,-1210,2165),(2315,-2330,1510),(890,2485,2470)),4,0,102⟩
/-- Rotation entry 3087 in the panel certificates modulo 241. -/
noncomputable def e241x3087 : Entry := ⟨((-890,485,3470),(-3430,610,-965),(-715,-3530,310)),4,0,213⟩
/-- Rotation entry 3088 in the panel certificates modulo 241. -/
noncomputable def e241x3088 : Entry :=
  ⟨((-2745,-2268,-624),(240,-1224,3393),(-2340,2535,1080)),0,5,14⟩
/-- Rotation entry 3089 in the panel certificates modulo 241. -/
noncomputable def e241x3089 : Entry :=
  ⟨((2651,-2410,-482),(-482,-1205,3374),(2410,2410,1205)),2,2,0⟩
/-- Rotation entry 3090 in the panel certificates modulo 241. -/
noncomputable def e241x3090 : Entry := ⟨((3374,-1205,482),(1205,2410,-2410),(482,2410,2651)),3,2,0⟩
/-- Rotation entry 3091 in the panel certificates modulo 241. -/
noncomputable def e241x3091 : Entry := ⟨((0,0,3615),(-3135,1800,0),(-1800,-3135,0)),0,0,4⟩
/-- Rotation entry 3092 in the panel certificates modulo 241. -/
noncomputable def e241x3092 : Entry :=
  ⟨((2340,1080,-2535),(-1455,-2340,-2340),(2340,-2535,1080)),0,0,13⟩
/-- Rotation entry 3093 in the panel certificates modulo 241. -/
noncomputable def e241x3093 : Entry :=
  ⟨((1440,-1080,3135),(-705,3240,1440),(-3240,-1185,1080)),0,0,24⟩
/-- Rotation entry 3094 in the panel certificates modulo 241. -/
noncomputable def e241x3094 : Entry :=
  ⟨((-1080,-2340,-2535),(-2340,-1455,2340),(2535,-2340,1080)),0,0,36⟩
/-- Rotation entry 3095 in the panel certificates modulo 241. -/
noncomputable def e241x3095 : Entry :=
  ⟨((-1080,-2535,2340),(-2340,2340,1455),(-2535,-1080,-2340)),0,0,44⟩
/-- Rotation entry 3096 in the panel certificates modulo 241. -/
noncomputable def e241x3096 : Entry :=
  ⟨((-1080,-3240,-1185),(1440,705,-3240),(-3135,1440,-1080)),0,0,50⟩
/-- Rotation entry 3097 in the panel certificates modulo 241. -/
noncomputable def e241x3097 : Entry :=
  ⟨((-1440,-3240,-705),(3135,-1080,-1440),(1080,-1185,3240)),0,0,51⟩
/-- Rotation entry 3098 in the panel certificates modulo 241. -/
noncomputable def e241x3098 : Entry :=
  ⟨((1080,-1185,-3240),(-1440,-3240,705),(3135,-1080,1440)),0,0,52⟩
/-- Rotation entry 3099 in the panel certificates modulo 241. -/
noncomputable def e241x3099 : Entry :=
  ⟨((1440,-3240,-705),(-3135,-1080,-1440),(-1080,-1185,3240)),0,0,54⟩
/-- Rotation entry 3100 in the panel certificates modulo 241. -/
noncomputable def e241x3100 : Entry :=
  ⟨((1080,-3240,-1185),(-1440,705,-3240),(3135,1440,-1080)),0,0,55⟩
/-- Rotation entry 3101 in the panel certificates modulo 241. -/
noncomputable def e241x3101 : Entry :=
  ⟨((-1260,-2520,2265),(3345,-540,1260),(540,-2535,-2520)),0,0,60⟩
/-- Rotation entry 3102 in the panel certificates modulo 241. -/
noncomputable def e241x3102 : Entry :=
  ⟨((1260,-2520,2265),(-3345,-540,1260),(-540,-2535,-2520)),0,0,61⟩
/-- Rotation entry 3103 in the panel certificates modulo 241. -/
noncomputable def e241x3103 : Entry :=
  ⟨((-2340,240,2745),(-2385,-1980,-1860),(1380,-3015,1440)),0,0,69⟩
/-- Rotation entry 3104 in the panel certificates modulo 241. -/
noncomputable def e241x3104 : Entry :=
  ⟨((1980,-3015,240),(-1860,-1440,-2745),(2385,1380,-2340)),0,0,70⟩
/-- Rotation entry 3105 in the panel certificates modulo 241. -/
noncomputable def e241x3105 : Entry := ⟨((495,-540,3540),(-1860,3015,720),(-3060,-1920,135)),0,0,94⟩
/-- Rotation entry 3106 in the panel certificates modulo 241. -/
noncomputable def e241x3106 : Entry := ⟨((-495,-540,3540),(1860,3015,720),(3060,-1920,135)),0,0,95⟩
/-- Rotation entry 3107 in the panel certificates modulo 241. -/
noncomputable def e241x3107 : Entry :=
  ⟨((1260,-3375,-300),(3000,1260,-1575),(-1575,-300,-3240)),0,0,100⟩
/-- Rotation entry 3108 in the panel certificates modulo 241. -/
noncomputable def e241x3108 : Entry :=
  ⟨((-1260,-3375,-300),(-3000,1260,-1575),(1575,-300,-3240)),0,0,101⟩
/-- Rotation entry 3109 in the panel certificates modulo 241. -/
noncomputable def e241x3109 : Entry :=
  ⟨((240,-1980,-3015),(2340,2385,-1380),(-2745,1860,-1440)),0,0,104⟩
/-- Rotation entry 3110 in the panel certificates modulo 241. -/
noncomputable def e241x3110 : Entry :=
  ⟨((-1860,-1980,2385),(-2745,-240,-2340),(1440,-3015,-1380)),0,0,106⟩
/-- Rotation entry 3111 in the panel certificates modulo 241. -/
noncomputable def e241x3111 : Entry :=
  ⟨((1860,-1980,2385),(2745,-240,-2340),(-1440,-3015,-1380)),0,0,107⟩
/-- Rotation entry 3112 in the panel certificates modulo 241. -/
noncomputable def e241x3112 : Entry :=
  ⟨((240,-2340,-2745),(-3015,1380,-1440),(1980,2385,-1860)),0,0,112⟩
/-- Rotation entry 3113 in the panel certificates modulo 241. -/
noncomputable def e241x3113 : Entry :=
  ⟨((-540,-3540,-495),(1920,135,-3060),(-3015,720,-1860)),0,0,114⟩
/-- Rotation entry 3114 in the panel certificates modulo 241. -/
noncomputable def e241x3114 : Entry :=
  ⟨((1860,-495,-3060),(3015,-540,1920),(-720,-3540,135)),0,0,116⟩
/-- Rotation entry 3115 in the panel certificates modulo 241. -/
noncomputable def e241x3115 : Entry :=
  ⟨((-240,-2745,2340),(-1980,-1860,-2385),(-3015,1440,1380)),0,0,117⟩
/-- Rotation entry 3116 in the panel certificates modulo 241. -/
noncomputable def e241x3116 : Entry :=
  ⟨((1920,-135,3060),(3015,720,-1860),(540,-3540,-495)),0,0,123⟩
/-- Rotation entry 3117 in the panel certificates modulo 241. -/
noncomputable def e241x3117 : Entry :=
  ⟨((3015,1380,-1440),(-240,-2340,-2745),(1980,-2385,1860)),0,0,125⟩
/-- Rotation entry 3118 in the panel certificates modulo 241. -/
noncomputable def e241x3118 : Entry :=
  ⟨((-1260,-1575,3000),(-3375,300,-1260),(300,-3240,-1575)),0,0,128⟩
/-- Rotation entry 3119 in the panel certificates modulo 241. -/
noncomputable def e241x3119 : Entry :=
  ⟨((1260,-1575,3000),(3375,300,-1260),(-300,-3240,-1575)),0,0,133⟩
/-- Rotation entry 3120 in the panel certificates modulo 241. -/
noncomputable def e241x3120 : Entry :=
  ⟨((1860,-3060,-495),(3015,1920,-540),(-720,135,-3540)),0,0,138⟩
/-- Rotation entry 3121 in the panel certificates modulo 241. -/
noncomputable def e241x3121 : Entry :=
  ⟨((-1860,-3060,-495),(-3015,1920,-540),(720,135,-3540)),0,0,147⟩
/-- Rotation entry 3122 in the panel certificates modulo 241. -/
noncomputable def e241x3122 : Entry :=
  ⟨((1980,240,-3015),(-1860,-2745,-1440),(2385,-2340,1380)),0,0,180⟩
/-- Rotation entry 3123 in the panel certificates modulo 241. -/
noncomputable def e241x3123 : Entry :=
  ⟨((1860,-2745,-1440),(-1980,240,-3015),(2385,2340,-1380)),0,0,185⟩
/-- Rotation entry 3124 in the panel certificates modulo 241. -/
noncomputable def e241x3124 : Entry := ⟨((2400,-2700,-135),(135,300,-3600),(2700,2385,300)),0,0,191⟩
/-- Rotation entry 3125 in the panel certificates modulo 241. -/
noncomputable def e241x3125 : Entry :=
  ⟨((3600,135,300),(300,-2700,-2385),(-135,-2400,2700)),0,0,193⟩
/-- Rotation entry 3126 in the panel certificates modulo 241. -/
noncomputable def e241x3126 : Entry := ⟨((2385,-2700,300),(300,-135,-3600),(2700,2400,135)),0,0,201⟩
/-- Rotation entry 3127 in the panel certificates modulo 241. -/
noncomputable def e241x3127 : Entry :=
  ⟨((1260,-3060,1455),(-2880,-1785,-1260),(-1785,720,3060)),0,0,219⟩
/-- Rotation entry 3128 in the panel certificates modulo 241. -/
noncomputable def e241x3128 : Entry :=
  ⟨((225,-3600,240),(-3600,-240,-225),(240,-225,-3600)),0,0,241⟩
/-- Rotation entry 3129 in the panel certificates modulo 241. -/
noncomputable def e241x3129 : Entry :=
  ⟨((-3110,-635,1730),(-965,-2330,-2590),(1570,-2690,1835)),2,0,20⟩
/-- Rotation entry 3130 in the panel certificates modulo 241. -/
noncomputable def e241x3130 : Entry :=
  ⟨((2510,-2485,-770),(1435,430,3290),(2170,2590,-1285)),2,0,23⟩
/-- Rotation entry 3131 in the panel certificates modulo 241. -/
noncomputable def e241x3131 : Entry :=
  ⟨((-1010,-890,-3355),(3310,805,-1210),(1045,-3410,590)),2,0,29⟩
/-- Rotation entry 3132 in the panel certificates modulo 241. -/
noncomputable def e241x3132 : Entry :=
  ⟨((-2290,-1765,2170),(-1570,-1510,-2885),(2315,-2770,190)),2,0,64⟩
/-- Rotation entry 3133 in the panel certificates modulo 241. -/
noncomputable def e241x3133 : Entry :=
  ⟨((-635,-2990,-1930),(-3470,85,1010),(790,-2030,2885)),2,0,78⟩
/-- Rotation entry 3134 in the panel certificates modulo 241. -/
noncomputable def e241x3134 : Entry := ⟨((1930,-635,2990),(1010,3470,85),(2885,-790,-2030)),2,0,81⟩
/-- Rotation entry 3135 in the panel certificates modulo 241. -/
noncomputable def e241x3135 : Entry :=
  ⟨((-2315,-2330,-1510),(-890,2485,-2470),(2630,-1210,-2165)),2,0,82⟩
/-- Rotation entry 3136 in the panel certificates modulo 241. -/
noncomputable def e241x3136 : Entry :=
  ⟨((-350,-2885,2150),(-1490,-1850,-2725),(-3275,1150,1010)),2,0,83⟩
/-- Rotation entry 3137 in the panel certificates modulo 241. -/
noncomputable def e241x3137 : Entry :=
  ⟨((-2885,-2150,350),(1150,-1010,3275),(1850,-2725,-1490)),2,0,96⟩
/-- Rotation entry 3138 in the panel certificates modulo 241. -/
noncomputable def e241x3138 : Entry := ⟨((1195,-110,3410),(-110,3610,155),(3410,155,-1190)),2,0,103⟩
/-- Rotation entry 3139 in the panel certificates modulo 241. -/
noncomputable def e241x3139 : Entry :=
  ⟨((590,-3355,1210),(1045,-1010,-3310),(-3410,-890,-805)),2,0,111⟩
/-- Rotation entry 3140 in the panel certificates modulo 241. -/
noncomputable def e241x3140 : Entry :=
  ⟨((-610,-3115,-1730),(2165,1070,-2690),(-2830,1490,-1685)),2,0,120⟩
/-- Rotation entry 3141 in the panel certificates modulo 241. -/
noncomputable def e241x3141 : Entry :=
  ⟨((-1490,-1685,-2830),(-3115,1730,610),(-1070,-2690,2165)),2,0,152⟩
/-- Rotation entry 3142 in the panel certificates modulo 241. -/
noncomputable def e241x3142 : Entry := ⟨((1090,-2210,2645),(3445,610,-910),(110,2795,2290)),2,0,164⟩
/-- Rotation entry 3143 in the panel certificates modulo 241. -/
noncomputable def e241x3143 : Entry :=
  ⟨((3355,-590,-1210),(1010,-1045,3310),(-890,-3410,-805)),2,0,184⟩
/-- Rotation entry 3144 in the panel certificates modulo 241. -/
noncomputable def e241x3144 : Entry :=
  ⟨((-1090,-3445,-110),(2210,-610,-2795),(2645,-910,2290)),2,0,203⟩
/-- Rotation entry 3145 in the panel certificates modulo 241. -/
noncomputable def e241x3145 : Entry :=
  ⟨((1310,-2155,2590),(-3355,-1090,790),(-310,2690,2395)),2,0,218⟩
/-- Rotation entry 3146 in the panel certificates modulo 241. -/
noncomputable def e241x3146 : Entry :=
  ⟨((-310,-2395,-2690),(-1310,2590,-2155),(3355,790,-1090)),2,0,229⟩
/-- Rotation entry 3147 in the panel certificates modulo 241. -/
noncomputable def e241x3147 : Entry := ⟨((3430,610,965),(-715,3530,310),(-890,-485,3470)),2,0,234⟩
/-- Rotation entry 3148 in the panel certificates modulo 241. -/
noncomputable def e241x3148 : Entry :=
  ⟨((2330,-1210,2485),(-1510,2165,2470),(2315,2630,-890)),2,0,237⟩
/-- Rotation entry 3149 in the panel certificates modulo 241. -/
noncomputable def e241x3149 : Entry :=
  ⟨((1056,-3015,-1692),(-2367,-1920,1944),(-2520,540,-2535)),0,2,10⟩
/-- Rotation entry 3150 in the panel certificates modulo 241. -/
noncomputable def e241x3150 : Entry :=
  ⟨((1455,-2340,2340),(-3276,-1380,657),(468,-2385,-2676)),0,2,15⟩
/-- Rotation entry 3151 in the panel certificates modulo 241. -/
noncomputable def e241x3151 : Entry :=
  ⟨((2169,0,2892),(2508,-1800,-1881),(-1440,-3135,1080)),0,2,22⟩
/-- Rotation entry 3152 in the panel certificates modulo 241. -/
noncomputable def e241x3152 : Entry :=
  ⟨((-2535,-540,2520),(-1944,-1920,-2367),(1692,-3015,1056)),0,2,41⟩
/-- Rotation entry 3153 in the panel certificates modulo 241. -/
noncomputable def e241x3153 : Entry := ⟨((3345,-1260,-540),(1188,3375,-516),(684,300,3537)),0,2,57⟩
/-- Rotation entry 3154 in the panel certificates modulo 241. -/
noncomputable def e241x3154 : Entry :=
  ⟨((3375,1260,-300),(-828,1455,-3204),(996,-3060,-1647)),0,2,134⟩
/-- Rotation entry 3155 in the panel certificates modulo 241. -/
noncomputable def e241x3155 : Entry :=
  ⟨((2961,-300,-2052),(-1380,2385,-2340),(-1548,-2700,-1839)),0,2,136⟩
/-- Rotation entry 3156 in the panel certificates modulo 241. -/
noncomputable def e241x3156 : Entry := ⟨((-273,-540,-3564),(3564,495,-348),(540,-3540,495)),0,2,137⟩
/-- Rotation entry 3157 in the panel certificates modulo 241. -/
noncomputable def e241x3157 : Entry := ⟨((3600,-135,300),(288,-300,-3591),(-159,-3600,288)),0,2,210⟩
/-- Rotation entry 3158 in the panel certificates modulo 241. -/
noncomputable def e241x3158 : Entry :=
  ⟨((36,-2745,-2352),(-3600,-240,225),(-327,2340,-2736)),0,2,235⟩
/-- Rotation entry 3159 in the panel certificates modulo 241. -/
noncomputable def e241x3159 : Entry := ⟨((0,0,3615),(3135,1800,0),(1800,-3135,0)),0,0,1⟩
/-- Rotation entry 3160 in the panel certificates modulo 241. -/
noncomputable def e241x3160 : Entry :=
  ⟨((1080,-2535,2340),(2340,2340,1455),(2535,-1080,-2340)),0,0,37⟩
/-- Rotation entry 3161 in the panel certificates modulo 241. -/
noncomputable def e241x3161 : Entry :=
  ⟨((-1080,-2535,-2340),(-2340,2340,-1455),(2535,1080,-2340)),0,0,43⟩
/-- Rotation entry 3162 in the panel certificates modulo 241. -/
noncomputable def e241x3162 : Entry :=
  ⟨((1860,-1440,-2745),(-1980,-3015,240),(2385,-1380,2340)),0,0,71⟩
/-- Rotation entry 3163 in the panel certificates modulo 241. -/
noncomputable def e241x3163 : Entry :=
  ⟨((2340,240,2745),(2385,-1980,-1860),(-1380,-3015,1440)),0,0,72⟩
/-- Rotation entry 3164 in the panel certificates modulo 241. -/
noncomputable def e241x3164 : Entry :=
  ⟨((-1260,-300,-3375),(-3000,-1575,1260),(1575,-3240,-300)),0,0,82⟩
/-- Rotation entry 3165 in the panel certificates modulo 241. -/
noncomputable def e241x3165 : Entry :=
  ⟨((-1920,-135,3060),(-3015,720,-1860),(-540,-3540,-495)),0,0,114⟩
/-- Rotation entry 3166 in the panel certificates modulo 241. -/
noncomputable def e241x3166 : Entry :=
  ⟨((-1980,-1860,2385),(3015,-1440,1380),(-240,-2745,-2340)),0,0,143⟩
/-- Rotation entry 3167 in the panel certificates modulo 241. -/
noncomputable def e241x3167 : Entry :=
  ⟨((1860,-1980,-2385),(-2745,240,-2340),(-1440,-3015,1380)),0,0,153⟩
/-- Rotation entry 3168 in the panel certificates modulo 241. -/
noncomputable def e241x3168 : Entry :=
  ⟨((-2385,-2700,300),(-300,-135,-3600),(-2700,2400,135)),0,0,200⟩
/-- Rotation entry 3169 in the panel certificates modulo 241. -/
noncomputable def e241x3169 : Entry :=
  ⟨((2880,-1260,-1785),(-1260,1455,-3060),(-1785,-3060,-720)),0,0,224⟩
/-- Rotation entry 3170 in the panel certificates modulo 241. -/
noncomputable def e241x3170 : Entry :=
  ⟨((-2880,-1260,-1785),(1260,1455,-3060),(1785,-3060,-720)),0,0,229⟩
/-- Rotation entry 3171 in the panel certificates modulo 241. -/
noncomputable def e241x3171 : Entry :=
  ⟨((3060,720,-1785),(1260,1785,2880),(1455,-3060,1260)),0,0,232⟩
/-- Rotation entry 3172 in the panel certificates modulo 241. -/
noncomputable def e241x3172 : Entry :=
  ⟨((2690,-2410,-155),(890,1205,-3290),(-2245,-2410,-1490)),2,0,3⟩
/-- Rotation entry 3173 in the panel certificates modulo 241. -/
noncomputable def e241x3173 : Entry :=
  ⟨((1370,-2890,-1685),(-485,1630,-3190),(-3310,-1435,-230)),2,0,13⟩
/-- Rotation entry 3174 in the panel certificates modulo 241. -/
noncomputable def e241x3174 : Entry :=
  ⟨((1925,-3010,550),(-2510,-1925,-1750),(1750,550,-3115)),2,0,88⟩
/-- Rotation entry 3175 in the panel certificates modulo 241. -/
noncomputable def e241x3175 : Entry := ⟨((2510,-2590,-245),(2555,2390,910),(-490,-805,3490)),2,0,92⟩
/-- Rotation entry 3176 in the panel certificates modulo 241. -/
noncomputable def e241x3176 : Entry :=
  ⟨((110,-1090,3445),(-2290,2645,910),(-2795,-2210,-610)),2,0,202⟩
/-- Rotation entry 3177 in the panel certificates modulo 241. -/
noncomputable def e241x3177 : Entry :=
  ⟨((-1730,-1685,2690),(-610,-2830,-2165),(3115,-1490,1070)),2,0,230⟩
/-- Rotation entry 3178 in the panel certificates modulo 241. -/
noncomputable def e241x3178 : Entry :=
  ⟨((1190,-2635,2170),(-2635,-2170,-1190),(-2170,1190,2635)),2,0,236⟩
/-- Rotation entry 3179 in the panel certificates modulo 241. -/
noncomputable def e241x3179 : Entry :=
  ⟨((2520,-540,2535),(-1056,3015,1692),(2367,1920,-1944)),0,2,10⟩
/-- Rotation entry 3180 in the panel certificates modulo 241. -/
noncomputable def e241x3180 : Entry :=
  ⟨((-240,-2340,-2745),(3393,-1080,624),(-1224,-2535,2268)),0,2,125⟩
/-- Rotation entry 3181 in the panel certificates modulo 241. -/
noncomputable def e241x3181 : Entry :=
  ⟨((828,-1455,3204),(3375,1260,-300),(-996,3060,1647)),0,2,134⟩
/-- Rotation entry 3182 in the panel certificates modulo 241. -/
noncomputable def e241x3182 : Entry :=
  ⟨((-1881,-3060,-408),(-408,720,-3519),(-3060,1785,720)),0,2,234⟩
/-- Rotation entry 3183 in the panel certificates modulo 241. -/
noncomputable def e241x3183 : Entry := ⟨((-266,-2885,2162),(-3605,190,-190),(-38,2170,2891)),2,2,14⟩
/-- Rotation entry 3184 in the panel certificates modulo 241. -/
noncomputable def e241x3184 : Entry := ⟨((1205,-3374,482),(-2410,-482,2651),(2410,1205,2410)),3,6,0⟩
/-- Rotation entry 3185 in the panel certificates modulo 241. -/
noncomputable def e241x3185 : Entry :=
  ⟨((-1455,-2340,-2340),(2340,1080,-2535),(-2340,2535,-1080)),0,0,13⟩
/-- Rotation entry 3186 in the panel certificates modulo 241. -/
noncomputable def e241x3186 : Entry :=
  ⟨((1455,-2340,-2340),(-2340,1080,-2535),(2340,2535,-1080)),0,0,16⟩
/-- Rotation entry 3187 in the panel certificates modulo 241. -/
noncomputable def e241x3187 : Entry :=
  ⟨((-1980,-3015,240),(1860,-1440,-2745),(-2385,1380,-2340)),0,0,71⟩
/-- Rotation entry 3188 in the panel certificates modulo 241. -/
noncomputable def e241x3188 : Entry :=
  ⟨((-1860,-495,-3060),(-3015,-540,1920),(720,-3540,135)),0,0,121⟩
/-- Rotation entry 3189 in the panel certificates modulo 241. -/
noncomputable def e241x3189 : Entry :=
  ⟨((-240,-2340,-2745),(3015,1380,-1440),(-1980,2385,-1860)),0,0,125⟩
/-- Rotation entry 3190 in the panel certificates modulo 241. -/
noncomputable def e241x3190 : Entry :=
  ⟨((-1860,-2745,-1440),(1980,240,-3015),(-2385,2340,-1380)),0,0,180⟩
/-- Rotation entry 3191 in the panel certificates modulo 241. -/
noncomputable def e241x3191 : Entry := ⟨((-85,-2170,2890),(-3610,-85,-170),(-170,2890,2165)),2,0,7⟩
/-- Rotation entry 3192 in the panel certificates modulo 241. -/
noncomputable def e241x3192 : Entry :=
  ⟨((-3190,-1210,1195),(-1595,3010,-1210),(-590,-1595,-3190)),2,0,10⟩
/-- Rotation entry 3193 in the panel certificates modulo 241. -/
noncomputable def e241x3193 : Entry :=
  ⟨((3125,-1750,490),(-490,-1750,-3125),(-1750,-2635,1750)),2,0,46⟩
/-- Rotation entry 3194 in the panel certificates modulo 241. -/
noncomputable def e241x3194 : Entry :=
  ⟨((2770,-2210,-715),(-2210,-2165,-1870),(-715,-1870,3010)),2,0,90⟩
/-- Rotation entry 3195 in the panel certificates modulo 241. -/
noncomputable def e241x3195 : Entry :=
  ⟨((3470,-310,-965),(-890,715,-3430),(-485,-3530,-610)),2,0,104⟩
/-- Rotation entry 3196 in the panel certificates modulo 241. -/
noncomputable def e241x3196 : Entry :=
  ⟨((770,-1285,-3290),(2510,-2170,1435),(-2485,-2590,430)),2,0,117⟩
/-- Rotation entry 3197 in the panel certificates modulo 241. -/
noncomputable def e241x3197 : Entry :=
  ⟨((-2030,85,2990),(-2885,-1010,-1930),(790,-3470,635)),2,0,174⟩
/-- Rotation entry 3198 in the panel certificates modulo 241. -/
noncomputable def e241x3198 : Entry :=
  ⟨((-1835,-1730,-2590),(-1570,3110,-965),(-2690,-635,2330)),2,0,175⟩
/-- Rotation entry 3199 in the panel certificates modulo 241. -/
noncomputable def e241x3199 : Entry :=
  ⟨((-3355,-1090,790),(1310,-2155,2590),(310,-2690,-2395)),2,0,218⟩
/-- Rotation entry 3200 in the panel certificates modulo 241. -/
noncomputable def e241x3200 : Entry :=
  ⟨((1150,-2990,-1675),(-3365,-650,-1150),(650,1925,-2990)),2,0,232⟩
/-- Rotation entry 3201 in the panel certificates modulo 241. -/
noncomputable def e241x3201 : Entry :=
  ⟨((2395,-2690,-310),(2590,2155,1310),(790,1090,-3355)),2,0,233⟩
/-- Rotation entry 3202 in the panel certificates modulo 241. -/
noncomputable def e241x3202 : Entry :=
  ⟨((-2635,-2170,-1190),(-2170,1190,2635),(-1190,2635,-2170)),2,0,236⟩
/-- Rotation entry 3203 in the panel certificates modulo 241. -/
noncomputable def e241x3203 : Entry := ⟨((-1080,-2892,1881),(-1440,2169,2508),(3135,0,1800)),0,6,2⟩
/-- Rotation entry 3204 in the panel certificates modulo 241. -/
noncomputable def e241x3204 : Entry :=
  ⟨((-2340,-1080,-2535),(-2745,624,2268),(240,-3393,1224)),0,6,14⟩
/-- Rotation entry 3205 in the panel certificates modulo 241. -/
noncomputable def e241x3205 : Entry :=
  ⟨((2340,-1080,-2535),(2745,624,2268),(-240,-3393,1224)),0,6,15⟩
/-- Rotation entry 3206 in the panel certificates modulo 241. -/
noncomputable def e241x3206 : Entry :=
  ⟨((-1440,-3135,1080),(1380,504,3303),(3015,-1728,-996)),0,6,22⟩
/-- Rotation entry 3207 in the panel certificates modulo 241. -/
noncomputable def e241x3207 : Entry :=
  ⟨((-3015,-1056,-1692),(1920,-2367,-1944),(-540,-2520,2535)),0,6,57⟩
/-- Rotation entry 3208 in the panel certificates modulo 241. -/
noncomputable def e241x3208 : Entry := ⟨((-3615,0,0),(0,-1428,-3321),(0,-3321,1428)),0,6,65⟩
/-- Rotation entry 3209 in the panel certificates modulo 241. -/
noncomputable def e241x3209 : Entry :=
  ⟨((-1260,-3375,300),(-3345,1188,-684),(540,-516,-3537)),0,6,79⟩
/-- Rotation entry 3210 in the panel certificates modulo 241. -/
noncomputable def e241x3210 : Entry :=
  ⟨((-1260,-3156,1233),(3060,-495,1860),(-1455,1692,2844)),0,6,83⟩
/-- Rotation entry 3211 in the panel certificates modulo 241. -/
noncomputable def e241x3211 : Entry :=
  ⟨((2535,-1944,1692),(2520,2367,-1056),(-540,1920,3015)),0,6,97⟩
/-- Rotation entry 3212 in the panel certificates modulo 241. -/
noncomputable def e241x3212 : Entry :=
  ⟨((3135,504,1728),(1440,1380,-3015),(1080,-3303,-996)),0,6,103⟩
/-- Rotation entry 3213 in the panel certificates modulo 241. -/
noncomputable def e241x3213 : Entry :=
  ⟨((-2880,-63,2184),(-1785,-2016,-2412),(1260,-3000,1575)),0,6,134⟩
/-- Rotation entry 3214 in the panel certificates modulo 241. -/
noncomputable def e241x3214 : Entry := ⟨((1260,657,3324),(3345,324,-1332),(540,-3540,495)),0,6,137⟩
/-- Rotation entry 3215 in the panel certificates modulo 241. -/
noncomputable def e241x3215 : Entry :=
  ⟨((135,-2400,-2700),(-1920,2241,-2088),(-3060,-1512,1191)),0,6,210⟩
/-- Rotation entry 3216 in the panel certificates modulo 241. -/
noncomputable def e241x3216 : Entry :=
  ⟨((-3060,-1455,-1260),(-495,-1692,3156),(1860,-2844,-1233)),0,6,230⟩
/-- Rotation entry 3217 in the panel certificates modulo 241. -/
noncomputable def e241x3217 : Entry :=
  ⟨((3060,-1785,-720),(135,1548,-3264),(-1920,-2736,-1377)),0,6,234⟩
/-- Rotation entry 3218 in the panel certificates modulo 241. -/
noncomputable def e241x3218 : Entry :=
  ⟨((-2410,-2410,-1205),(-1205,-482,3374),(2410,-2651,482)),2,5,0⟩
/-- Rotation entry 3219 in the panel certificates modulo 241. -/
noncomputable def e241x3219 : Entry :=
  ⟨((2410,-2410,-1205),(1205,-482,3374),(-2410,-2651,482)),3,5,0⟩
/-- Rotation entry 3220 in the panel certificates modulo 241. -/
noncomputable def e241x3220 : Entry :=
  ⟨((-2651,-2410,-482),(482,-1205,3374),(-2410,2410,1205)),3,3,0⟩
/-- Rotation entry 3221 in the panel certificates modulo 241. -/
noncomputable def e241x3221 : Entry :=
  ⟨((-1205,-3374,482),(2410,-482,2651),(-2410,1205,2410)),2,6,0⟩
/-- Rotation entry 3222 in the panel certificates modulo 241. -/
noncomputable def e241x3222 : Entry :=
  ⟨((1080,-2340,-2535),(2340,-1455,2340),(-2535,-2340,1080)),0,0,45⟩
/-- Rotation entry 3223 in the panel certificates modulo 241. -/
noncomputable def e241x3223 : Entry :=
  ⟨((-2690,-2410,-155),(-890,1205,-3290),(2245,-2410,-1490)),3,0,2⟩
/-- Rotation entry 3224 in the panel certificates modulo 241. -/
noncomputable def e241x3224 : Entry :=
  ⟨((3190,-1210,1195),(1595,3010,-1210),(590,-1595,-3190)),3,0,7⟩
/-- Rotation entry 3225 in the panel certificates modulo 241. -/
noncomputable def e241x3225 : Entry := ⟨((85,-2170,2890),(3610,-85,-170),(170,2890,2165)),3,0,10⟩
/-- Rotation entry 3226 in the panel certificates modulo 241. -/
noncomputable def e241x3226 : Entry :=
  ⟨((-3125,-1750,490),(490,-1750,-3125),(1750,-2635,1750)),3,0,35⟩
/-- Rotation entry 3227 in the panel certificates modulo 241. -/
noncomputable def e241x3227 : Entry :=
  ⟨((2290,-1765,2170),(1570,-1510,-2885),(-2315,-2770,190)),3,0,57⟩
/-- Rotation entry 3228 in the panel certificates modulo 241. -/
noncomputable def e241x3228 : Entry := ⟨((635,-2990,-1930),(3470,85,1010),(-790,-2030,2885)),3,0,79⟩
/-- Rotation entry 3229 in the panel certificates modulo 241. -/
noncomputable def e241x3229 : Entry :=
  ⟨((-2770,-2210,-715),(2210,-2165,-1870),(715,-1870,3010)),3,0,83⟩
/-- Rotation entry 3230 in the panel certificates modulo 241. -/
noncomputable def e241x3230 : Entry :=
  ⟨((2885,-2150,350),(-1150,-1010,3275),(-1850,-2725,-1490)),3,0,93⟩
/-- Rotation entry 3231 in the panel certificates modulo 241. -/
noncomputable def e241x3231 : Entry :=
  ⟨((-2510,-2590,-245),(-2555,2390,910),(490,-805,3490)),3,0,97⟩
/-- Rotation entry 3232 in the panel certificates modulo 241. -/
noncomputable def e241x3232 : Entry :=
  ⟨((-3470,-310,-965),(890,715,-3430),(485,-3530,-610)),3,0,109⟩
/-- Rotation entry 3233 in the panel certificates modulo 241. -/
noncomputable def e241x3233 : Entry :=
  ⟨((610,-3115,-1730),(-2165,1070,-2690),(2830,1490,-1685)),3,0,117⟩
/-- Rotation entry 3234 in the panel certificates modulo 241. -/
noncomputable def e241x3234 : Entry :=
  ⟨((-770,-1285,-3290),(-2510,-2170,1435),(2485,-2590,430)),3,0,120⟩
/-- Rotation entry 3235 in the panel certificates modulo 241. -/
noncomputable def e241x3235 : Entry :=
  ⟨((1835,-1730,-2590),(1570,3110,-965),(2690,-635,2330)),3,0,174⟩
/-- Rotation entry 3236 in the panel certificates modulo 241. -/
noncomputable def e241x3236 : Entry :=
  ⟨((2030,85,2990),(2885,-1010,-1930),(-790,-3470,635)),3,0,175⟩
/-- Rotation entry 3237 in the panel certificates modulo 241. -/
noncomputable def e241x3237 : Entry :=
  ⟨((1090,-3445,-110),(-2210,-610,-2795),(-2645,-910,2290)),3,0,210⟩
/-- Rotation entry 3238 in the panel certificates modulo 241. -/
noncomputable def e241x3238 : Entry :=
  ⟨((3355,-1090,790),(-1310,-2155,2590),(-310,-2690,-2395)),3,0,219⟩
/-- Rotation entry 3239 in the panel certificates modulo 241. -/
noncomputable def e241x3239 : Entry :=
  ⟨((-2395,-2690,-310),(-2590,2155,1310),(-790,1090,-3355)),3,0,232⟩
/-- Rotation entry 3240 in the panel certificates modulo 241. -/
noncomputable def e241x3240 : Entry :=
  ⟨((-1150,-2990,-1675),(3365,-650,-1150),(-650,1925,-2990)),3,0,233⟩
/-- Rotation entry 3241 in the panel certificates modulo 241. -/
noncomputable def e241x3241 : Entry :=
  ⟨((-2330,-1210,2485),(1510,2165,2470),(-2315,2630,-890)),3,0,236⟩
/-- Rotation entry 3242 in the panel certificates modulo 241. -/
noncomputable def e241x3242 : Entry :=
  ⟨((2635,-2170,-1190),(2170,1190,2635),(1190,2635,-2170)),3,0,237⟩
/-- Rotation entry 3243 in the panel certificates modulo 241. -/
noncomputable def e241x3243 : Entry := ⟨((1080,-2892,1881),(1440,2169,2508),(-3135,0,1800)),0,6,3⟩
/-- Rotation entry 3244 in the panel certificates modulo 241. -/
noncomputable def e241x3244 : Entry :=
  ⟨((1440,-3135,1080),(-1380,504,3303),(-3015,-1728,-996)),0,6,19⟩
/-- Rotation entry 3245 in the panel certificates modulo 241. -/
noncomputable def e241x3245 : Entry :=
  ⟨((3015,-1056,-1692),(-1920,-2367,-1944),(540,-2520,2535)),0,6,64⟩
/-- Rotation entry 3246 in the panel certificates modulo 241. -/
noncomputable def e241x3246 : Entry :=
  ⟨((1260,-3375,300),(3345,1188,-684),(-540,-516,-3537)),0,6,78⟩
/-- Rotation entry 3247 in the panel certificates modulo 241. -/
noncomputable def e241x3247 : Entry :=
  ⟨((1260,-3156,1233),(-3060,-495,1860),(1455,1692,2844)),0,6,90⟩
/-- Rotation entry 3248 in the panel certificates modulo 241. -/
noncomputable def e241x3248 : Entry :=
  ⟨((-2535,-1944,1692),(-2520,2367,-1056),(540,1920,3015)),0,6,92⟩
/-- Rotation entry 3249 in the panel certificates modulo 241. -/
noncomputable def e241x3249 : Entry :=
  ⟨((-3135,504,1728),(-1440,1380,-3015),(-1080,-3303,-996)),0,6,110⟩
/-- Rotation entry 3250 in the panel certificates modulo 241. -/
noncomputable def e241x3250 : Entry :=
  ⟨((2880,-63,2184),(1785,-2016,-2412),(-1260,-3000,1575)),0,6,127⟩
/-- Rotation entry 3251 in the panel certificates modulo 241. -/
noncomputable def e241x3251 : Entry :=
  ⟨((-1260,657,3324),(-3345,324,-1332),(-540,-3540,495)),0,6,148⟩
/-- Rotation entry 3252 in the panel certificates modulo 241. -/
noncomputable def e241x3252 : Entry :=
  ⟨((-135,-2400,-2700),(1920,2241,-2088),(3060,-1512,1191)),0,6,203⟩
/-- Rotation entry 3253 in the panel certificates modulo 241. -/
noncomputable def e241x3253 : Entry :=
  ⟨((3060,-1455,-1260),(495,-1692,3156),(-1860,-2844,-1233)),0,6,223⟩
/-- Rotation entry 3254 in the panel certificates modulo 241. -/
noncomputable def e241x3254 : Entry :=
  ⟨((-3060,-1785,-720),(135,-1548,3264),(1920,-2736,-1377)),0,6,231⟩
/-- Rotation entry 3255 in the panel certificates modulo 241. -/
noncomputable def e241x3255 : Entry :=
  ⟨((-3374,-1205,482),(-1205,2410,-2410),(-482,2410,2651)),2,3,0⟩
/-- Rotation entry 3256 in the panel certificates modulo 241. -/
noncomputable def e241x3256 : Entry :=
  ⟨((1080,-2535,-2340),(2340,2340,-1455),(-2535,1080,-2340)),0,0,38⟩
/-- Rotation entry 3257 in the panel certificates modulo 241. -/
noncomputable def e241x3257 : Entry :=
  ⟨((2520,-2265,1260),(-540,1260,3345),(-2535,-2520,540)),0,0,47⟩
/-- Rotation entry 3258 in the panel certificates modulo 241. -/
noncomputable def e241x3258 : Entry :=
  ⟨((-1080,-1185,-3240),(1440,-3240,705),(-3135,-1080,1440)),0,0,53⟩
/-- Rotation entry 3259 in the panel certificates modulo 241. -/
noncomputable def e241x3259 : Entry :=
  ⟨((-1860,-1440,-2745),(1980,-3015,240),(-2385,-1380,2340)),0,0,70⟩
/-- Rotation entry 3260 in the panel certificates modulo 241. -/
noncomputable def e241x3260 : Entry :=
  ⟨((1260,-300,-3375),(3000,-1575,1260),(-1575,-3240,-300)),0,0,75⟩
/-- Rotation entry 3261 in the panel certificates modulo 241. -/
noncomputable def e241x3261 : Entry :=
  ⟨((-240,-1980,-3015),(-2340,2385,-1380),(2745,1860,-1440)),0,0,109⟩
/-- Rotation entry 3262 in the panel certificates modulo 241. -/
noncomputable def e241x3262 : Entry :=
  ⟨((240,-2745,2340),(1980,-1860,-2385),(3015,1440,1380)),0,0,120⟩
/-- Rotation entry 3263 in the panel certificates modulo 241. -/
noncomputable def e241x3263 : Entry :=
  ⟨((1980,-1860,2385),(-3015,-1440,1380),(240,-2745,-2340)),0,0,142⟩
/-- Rotation entry 3264 in the panel certificates modulo 241. -/
noncomputable def e241x3264 : Entry :=
  ⟨((-1860,-1980,-2385),(2745,240,-2340),(1440,-3015,1380)),0,0,156⟩
/-- Rotation entry 3265 in the panel certificates modulo 241. -/
noncomputable def e241x3265 : Entry :=
  ⟨((-1980,240,-3015),(1860,-2745,-1440),(-2385,-2340,1380)),0,0,185⟩
/-- Rotation entry 3266 in the panel certificates modulo 241. -/
noncomputable def e241x3266 : Entry :=
  ⟨((-3600,135,300),(-300,-2700,-2385),(135,-2400,2700)),0,0,188⟩
/-- Rotation entry 3267 in the panel certificates modulo 241. -/
noncomputable def e241x3267 : Entry :=
  ⟨((-1260,-3060,1455),(2880,-1785,-1260),(1785,720,3060)),0,0,218⟩
/-- Rotation entry 3268 in the panel certificates modulo 241. -/
noncomputable def e241x3268 : Entry :=
  ⟨((-3060,720,-1785),(-1260,1785,2880),(-1455,-3060,1260)),0,0,233⟩
/-- Rotation entry 3269 in the panel certificates modulo 241. -/
noncomputable def e241x3269 : Entry :=
  ⟨((-225,-3600,240),(3600,-240,-225),(-240,-225,-3600)),0,0,240⟩
/-- Rotation entry 3270 in the panel certificates modulo 241. -/
noncomputable def e241x3270 : Entry :=
  ⟨((-1370,-2890,-1685),(485,1630,-3190),(3310,-1435,-230)),3,0,16⟩
/-- Rotation entry 3271 in the panel certificates modulo 241. -/
noncomputable def e241x3271 : Entry :=
  ⟨((3110,-635,1730),(965,-2330,-2590),(-1570,-2690,1835)),3,0,21⟩
/-- Rotation entry 3272 in the panel certificates modulo 241. -/
noncomputable def e241x3272 : Entry :=
  ⟨((1010,-890,-3355),(-3310,805,-1210),(-1045,-3410,590)),3,0,28⟩
/-- Rotation entry 3273 in the panel certificates modulo 241. -/
noncomputable def e241x3273 : Entry :=
  ⟨((-1930,-635,2990),(-1010,3470,85),(-2885,-790,-2030)),3,0,76⟩
/-- Rotation entry 3274 in the panel certificates modulo 241. -/
noncomputable def e241x3274 : Entry :=
  ⟨((-1925,-3010,550),(2510,-1925,-1750),(-1750,550,-3115)),3,0,85⟩
/-- Rotation entry 3275 in the panel certificates modulo 241. -/
noncomputable def e241x3275 : Entry :=
  ⟨((350,-2885,2150),(1490,-1850,-2725),(3275,1150,1010)),3,0,90⟩
/-- Rotation entry 3276 in the panel certificates modulo 241. -/
noncomputable def e241x3276 : Entry :=
  ⟨((-1195,-110,3410),(110,3610,155),(-3410,155,-1190)),3,0,110⟩
/-- Rotation entry 3277 in the panel certificates modulo 241. -/
noncomputable def e241x3277 : Entry :=
  ⟨((-1090,-2210,2645),(-3445,610,-910),(-110,2795,2290)),3,0,169⟩
/-- Rotation entry 3278 in the panel certificates modulo 241. -/
noncomputable def e241x3278 : Entry :=
  ⟨((-110,-1090,3445),(2290,2645,910),(2795,-2210,-610)),3,0,199⟩
/-- Rotation entry 3279 in the panel certificates modulo 241. -/
noncomputable def e241x3279 : Entry :=
  ⟨((-1310,-2155,2590),(3355,-1090,790),(310,2690,2395)),3,0,219⟩
/-- Rotation entry 3280 in the panel certificates modulo 241. -/
noncomputable def e241x3280 : Entry :=
  ⟨((1730,-1685,2690),(610,-2830,-2165),(-3115,-1490,1070)),3,0,223⟩
/-- Rotation entry 3281 in the panel certificates modulo 241. -/
noncomputable def e241x3281 : Entry :=
  ⟨((-1190,-2635,2170),(2635,-2170,-1190),(2170,1190,2635)),3,0,237⟩
/-- Rotation entry 3282 in the panel certificates modulo 241. -/
noncomputable def e241x3282 : Entry :=
  ⟨((-2520,-540,2535),(1056,3015,1692),(-2367,1920,-1944)),0,3,7⟩
/-- Rotation entry 3283 in the panel certificates modulo 241. -/
noncomputable def e241x3283 : Entry :=
  ⟨((-1455,-2340,2340),(3276,-1380,657),(-468,-2385,-2676)),0,3,14⟩
/-- Rotation entry 3284 in the panel certificates modulo 241. -/
noncomputable def e241x3284 : Entry :=
  ⟨((-2169,0,2892),(-2508,-1800,-1881),(1440,-3135,1080)),0,3,19⟩
/-- Rotation entry 3285 in the panel certificates modulo 241. -/
noncomputable def e241x3285 : Entry :=
  ⟨((-2535,540,-2520),(1944,-1920,-2367),(-1692,-3015,1056)),0,3,40⟩
/-- Rotation entry 3286 in the panel certificates modulo 241. -/
noncomputable def e241x3286 : Entry :=
  ⟨((-3345,-1260,-540),(-1188,3375,-516),(-684,300,3537)),0,3,64⟩
/-- Rotation entry 3287 in the panel certificates modulo 241. -/
noncomputable def e241x3287 : Entry :=
  ⟨((240,-2340,-2745),(-3393,-1080,624),(1224,-2535,2268)),0,3,112⟩
/-- Rotation entry 3288 in the panel certificates modulo 241. -/
noncomputable def e241x3288 : Entry :=
  ⟨((-828,-1455,3204),(-3375,1260,-300),(996,3060,1647)),0,3,127⟩
/-- Rotation entry 3289 in the panel certificates modulo 241. -/
noncomputable def e241x3289 : Entry :=
  ⟨((273,-540,-3564),(-3564,495,-348),(-540,-3540,495)),0,3,148⟩
/-- Rotation entry 3290 in the panel certificates modulo 241. -/
noncomputable def e241x3290 : Entry :=
  ⟨((-3600,-135,300),(-288,-300,-3591),(159,-3600,288)),0,3,203⟩
/-- Rotation entry 3291 in the panel certificates modulo 241. -/
noncomputable def e241x3291 : Entry := ⟨((1881,-3060,-408),(408,720,-3519),(3060,1785,720)),0,3,231⟩
/-- Rotation entry 3292 in the panel certificates modulo 241. -/
noncomputable def e241x3292 : Entry := ⟨((266,-2885,2162),(3605,190,-190),(38,2170,2891)),3,3,15⟩
/-- Rotation entry 3293 in the panel certificates modulo 241. -/
noncomputable def e241x3293 : Entry :=
  ⟨((-2340,1080,-2535),(1455,-2340,-2340),(-2340,-2535,1080)),0,0,16⟩
/-- Rotation entry 3294 in the panel certificates modulo 241. -/
noncomputable def e241x3294 : Entry :=
  ⟨((-1440,-1080,3135),(705,3240,1440),(3240,-1185,1080)),0,0,17⟩
/-- Rotation entry 3295 in the panel certificates modulo 241. -/
noncomputable def e241x3295 : Entry :=
  ⟨((-3015,1380,-1440),(240,-2340,-2745),(-1980,-2385,1860)),0,0,112⟩
/-- Rotation entry 3296 in the panel certificates modulo 241. -/
noncomputable def e241x3296 : Entry :=
  ⟨((540,-3540,-495),(-1920,135,-3060),(3015,720,-1860)),0,0,123⟩
/-- Rotation entry 3297 in the panel certificates modulo 241. -/
noncomputable def e241x3297 : Entry :=
  ⟨((-2510,-2485,-770),(-1435,430,3290),(-2170,2590,-1285)),3,0,18⟩
/-- Rotation entry 3298 in the panel certificates modulo 241. -/
noncomputable def e241x3298 : Entry :=
  ⟨((2315,-2330,-1510),(890,2485,-2470),(-2630,-1210,-2165)),3,0,75⟩
/-- Rotation entry 3299 in the panel certificates modulo 241. -/
noncomputable def e241x3299 : Entry :=
  ⟨((-590,-3355,1210),(-1045,-1010,-3310),(3410,-890,-805)),3,0,126⟩
/-- Rotation entry 3300 in the panel certificates modulo 241. -/
noncomputable def e241x3300 : Entry :=
  ⟨((1490,-1685,-2830),(3115,1730,610),(1070,-2690,2165)),3,0,157⟩
/-- Rotation entry 3301 in the panel certificates modulo 241. -/
noncomputable def e241x3301 : Entry :=
  ⟨((-3355,-590,-1210),(-1010,-1045,3310),(890,-3410,-805)),3,0,181⟩
/-- Rotation entry 3302 in the panel certificates modulo 241. -/
noncomputable def e241x3302 : Entry :=
  ⟨((310,-2395,-2690),(1310,2590,-2155),(-3355,790,-1090)),3,0,224⟩
/-- Rotation entry 3303 in the panel certificates modulo 241. -/
noncomputable def e241x3303 : Entry := ⟨((-3430,610,965),(715,3530,310),(890,-485,3470)),3,0,231⟩
/-- Rotation entry 3304 in the panel certificates modulo 241. -/
noncomputable def e241x3304 : Entry :=
  ⟨((-1056,-3015,-1692),(2367,-1920,1944),(2520,540,-2535)),0,3,7⟩
/-- Rotation entry 3305 in the panel certificates modulo 241. -/
noncomputable def e241x3305 : Entry :=
  ⟨((-3375,1260,-300),(828,1455,-3204),(-996,-3060,-1647)),0,3,127⟩
/-- Rotation entry 3306 in the panel certificates modulo 241. -/
noncomputable def e241x3306 : Entry :=
  ⟨((-2961,-300,-2052),(1380,2385,-2340),(1548,-2700,-1839)),0,3,149⟩
/-- Rotation entry 3307 in the panel certificates modulo 241. -/
noncomputable def e241x3307 : Entry :=
  ⟨((-36,-2745,-2352),(3600,-240,225),(-327,-2340,2736)),0,3,238⟩
/-- Rotation entry 3308 in the panel certificates modulo 241. -/
noncomputable def e241x3308 : Entry :=
  ⟨((1205,3374,-482),(2410,-1205,-2410),(2410,-482,2651)),2,6,0⟩
/-- Rotation entry 3309 in the panel certificates modulo 241. -/
noncomputable def e241x3309 : Entry :=
  ⟨((-1205,3374,-482),(-2410,-1205,-2410),(-2410,-482,2651)),3,6,0⟩
/-- Rotation entry 3310 in the panel certificates modulo 241. -/
noncomputable def e241x3310 : Entry := ⟨((2410,2651,482),(1205,-482,-3374),(2410,-2410,1205)),4,6,0⟩
/-- Rotation entry 3311 in the panel certificates modulo 241. -/
noncomputable def e241x3311 : Entry :=
  ⟨((2630,2165,-1210),(-2315,1510,-2330),(-890,2470,2485)),1,0,78⟩
/-- Rotation entry 3312 in the panel certificates modulo 241. -/
noncomputable def e241x3312 : Entry :=
  ⟨((-1510,2315,2330),(-2470,890,-2485),(2165,2630,-1210)),1,0,129⟩
/-- Rotation entry 3313 in the panel certificates modulo 241. -/
noncomputable def e241x3313 : Entry :=
  ⟨((-1510,2330,2315),(2470,2485,-890),(2165,-1210,2630)),1,0,131⟩
/-- Rotation entry 3314 in the panel certificates modulo 241. -/
noncomputable def e241x3314 : Entry := ⟨((-1080,1881,2892),(-3135,-1800,0),(1440,-2508,2169)),0,6,1⟩
/-- Rotation entry 3315 in the panel certificates modulo 241. -/
noncomputable def e241x3315 : Entry :=
  ⟨((-1440,2169,2508),(-1080,-2892,1881),(-3135,0,-1800)),0,6,2⟩
/-- Rotation entry 3316 in the panel certificates modulo 241. -/
noncomputable def e241x3316 : Entry :=
  ⟨((2520,-1089,2352),(-2265,-2520,1260),(1260,-2352,-2439)),0,6,6⟩
/-- Rotation entry 3317 in the panel certificates modulo 241. -/
noncomputable def e241x3317 : Entry := ⟨((1260,3345,540),(3375,-1188,-516),(300,-684,3537)),0,6,9⟩
/-- Rotation entry 3318 in the panel certificates modulo 241. -/
noncomputable def e241x3318 : Entry :=
  ⟨((2745,-624,-2268),(-240,3393,-1224),(2340,1080,2535)),0,6,14⟩
/-- Rotation entry 3319 in the panel certificates modulo 241. -/
noncomputable def e241x3319 : Entry :=
  ⟨((2745,624,2268),(2340,-1080,-2535),(240,3393,-1224)),0,6,15⟩
/-- Rotation entry 3320 in the panel certificates modulo 241. -/
noncomputable def e241x3320 : Entry :=
  ⟨((240,1224,3393),(2745,-2268,624),(-2340,-2535,1080)),0,6,16⟩
/-- Rotation entry 3321 in the panel certificates modulo 241. -/
noncomputable def e241x3321 : Entry := ⟨((-495,-348,3564),(-3540,-495,-540),(-540,3564,273)),0,6,89⟩
/-- Rotation entry 3322 in the panel certificates modulo 241. -/
noncomputable def e241x3322 : Entry :=
  ⟨((2340,-2385,1380),(1455,-468,-3276),(2340,2676,657)),0,6,109⟩
/-- Rotation entry 3323 in the panel certificates modulo 241. -/
noncomputable def e241x3323 : Entry :=
  ⟨((3015,-1380,1440),(1380,-441,-3312),(1440,3312,159)),0,6,112⟩
/-- Rotation entry 3324 in the panel certificates modulo 241. -/
noncomputable def e241x3324 : Entry :=
  ⟨((2400,2241,1512),(-2700,2088,1191),(135,1920,-3060)),0,6,175⟩
/-- Rotation entry 3325 in the panel certificates modulo 241. -/
noncomputable def e241x3325 : Entry :=
  ⟨((-3375,828,996),(-300,-3204,1647),(1260,1455,3060)),0,6,215⟩
/-- Rotation entry 3326 in the panel certificates modulo 241. -/
noncomputable def e241x3326 : Entry :=
  ⟨((-1785,-1260,2880),(1260,-3321,-672),(2880,672,2079)),0,6,221⟩
/-- Rotation entry 3327 in the panel certificates modulo 241. -/
noncomputable def e241x3327 : Entry :=
  ⟨((-495,3156,1692),(-1860,1233,-2844),(-3060,-1260,1455)),0,6,227⟩
/-- Rotation entry 3328 in the panel certificates modulo 241. -/
noncomputable def e241x3328 : Entry :=
  ⟨((-720,3519,408),(1785,720,-3060),(-3060,-408,-1881)),0,6,228⟩
/-- Rotation entry 3329 in the panel certificates modulo 241. -/
noncomputable def e241x3329 : Entry :=
  ⟨((2635,2254,-1022),(2170,-2822,-629),(-1190,-155,-3410)),1,6,135⟩
/-- Rotation entry 3330 in the panel certificates modulo 241. -/
noncomputable def e241x3330 : Entry :=
  ⟨((-2745,624,2268),(-2340,-1080,-2535),(-240,3393,-1224)),0,6,14⟩
/-- Rotation entry 3331 in the panel certificates modulo 241. -/
noncomputable def e241x3331 : Entry :=
  ⟨((1575,-792,3156),(300,-3456,-1017),(3240,705,-1440)),0,6,26⟩
/-- Rotation entry 3332 in the panel certificates modulo 241. -/
noncomputable def e241x3332 : Entry :=
  ⟨((1185,-1080,3240),(3240,-729,-1428),(1080,3372,729)),0,6,28⟩
/-- Rotation entry 3333 in the panel certificates modulo 241. -/
noncomputable def e241x3333 : Entry :=
  ⟨((-1185,-1080,3240),(-3240,-729,-1428),(-1080,3372,729)),0,6,29⟩
/-- Rotation entry 3334 in the panel certificates modulo 241. -/
noncomputable def e241x3334 : Entry :=
  ⟨((-1440,-159,3312),(-3015,-1440,-1380),(-1380,3312,-441)),0,6,120⟩
/-- Rotation entry 3335 in the panel certificates modulo 241. -/
noncomputable def e241x3335 : Entry :=
  ⟨((-240,2745,2340),(-3600,-36,-327),(225,2352,-2736)),0,6,142⟩
/-- Rotation entry 3336 in the panel certificates modulo 241. -/
noncomputable def e241x3336 : Entry := ⟨((-2485,2510,770),(2330,2597,-946),(1210,154,3403)),1,6,31⟩
/-- Rotation entry 3337 in the panel certificates modulo 241. -/
noncomputable def e241x3337 : Entry :=
  ⟨((-2315,1570,2290),(-1510,-3214,677),(2330,-523,2714)),1,6,155⟩
/-- Rotation entry 3338 in the panel certificates modulo 241. -/
noncomputable def e241x3338 : Entry :=
  ⟨((3000,1260,1575),(-1260,3375,-300),(1575,300,-3240)),0,0,78⟩
/-- Rotation entry 3339 in the panel certificates modulo 241. -/
noncomputable def e241x3339 : Entry :=
  ⟨((-2795,-110,2290),(-610,-3445,-910),(2210,-1090,2645)),1,0,89⟩
/-- Rotation entry 3340 in the panel certificates modulo 241. -/
noncomputable def e241x3340 : Entry := ⟨((3550,490,475),(250,-3275,1510),(635,-1450,-3250)),1,0,103⟩
/-- Rotation entry 3341 in the panel certificates modulo 241. -/
noncomputable def e241x3341 : Entry :=
  ⟨((-190,-2170,2885),(-2770,-1765,-1510),(-2315,2290,1570)),1,0,109⟩
/-- Rotation entry 3342 in the panel certificates modulo 241. -/
noncomputable def e241x3342 : Entry :=
  ⟨((1835,-2590,1730),(-2690,-2330,-635),(-1570,965,3110)),1,0,178⟩
/-- Rotation entry 3343 in the panel certificates modulo 241. -/
noncomputable def e241x3343 : Entry :=
  ⟨((310,-2690,2395),(-3355,-1090,-790),(-1310,2155,2590)),1,0,228⟩
/-- Rotation entry 3344 in the panel certificates modulo 241. -/
noncomputable def e241x3344 : Entry :=
  ⟨((2385,1380,-2340),(-2700,1548,-1839),(300,2961,2052)),0,6,70⟩
/-- Rotation entry 3345 in the panel certificates modulo 241. -/
noncomputable def e241x3345 : Entry := ⟨((1920,540,3015),(-3060,495,1860),(135,3540,-720)),0,0,177⟩
/-- Rotation entry 3346 in the panel certificates modulo 241. -/
noncomputable def e241x3346 : Entry :=
  ⟨((135,2700,2400),(-300,-2385,2700),(-3600,300,-135)),0,0,192⟩
/-- Rotation entry 3347 in the panel certificates modulo 241. -/
noncomputable def e241x3347 : Entry := ⟨((3410,1190,155),(-1195,3410,110),(-110,-155,3610)),1,0,107⟩
/-- Rotation entry 3348 in the panel certificates modulo 241. -/
noncomputable def e241x3348 : Entry :=
  ⟨((610,-1730,3115),(2830,-1685,-1490),(-2165,-2690,-1070)),1,0,112⟩
/-- Rotation entry 3349 in the panel certificates modulo 241. -/
noncomputable def e241x3349 : Entry :=
  ⟨((-1675,2990,-1150),(-1150,650,3365),(2990,1925,650)),1,0,218⟩
/-- Rotation entry 3350 in the panel certificates modulo 241. -/
noncomputable def e241x3350 : Entry := ⟨((3375,1188,516),(-300,-684,3537),(-1260,3345,540)),0,6,8⟩
/-- Rotation entry 3351 in the panel certificates modulo 241. -/
noncomputable def e241x3351 : Entry :=
  ⟨((2265,-2520,1260),(-2520,-1089,2352),(1260,2352,2439)),0,6,11⟩
/-- Rotation entry 3352 in the panel certificates modulo 241. -/
noncomputable def e241x3352 : Entry :=
  ⟨((-1575,-792,3156),(-300,-3456,-1017),(-3240,705,-1440)),0,6,31⟩
/-- Rotation entry 3353 in the panel certificates modulo 241. -/
noncomputable def e241x3353 : Entry :=
  ⟨((-540,-273,3564),(-3540,540,-495),(-495,-3564,-348)),0,6,88⟩
/-- Rotation entry 3354 in the panel certificates modulo 241. -/
noncomputable def e241x3354 : Entry :=
  ⟨((1080,1440,3135),(-1185,3240,-1080),(3240,705,-1440)),0,0,26⟩
/-- Rotation entry 3355 in the panel certificates modulo 241. -/
noncomputable def e241x3355 : Entry :=
  ⟨((-1080,1440,3135),(1185,3240,-1080),(-3240,705,-1440)),0,0,31⟩
/-- Rotation entry 3356 in the panel certificates modulo 241. -/
noncomputable def e241x3356 : Entry := ⟨((3610,85,-170),(-85,-2170,-2890),(170,-2890,2165)),1,0,8⟩
/-- Rotation entry 3357 in the panel certificates modulo 241. -/
noncomputable def e241x3357 : Entry := ⟨((475,3550,490),(-1510,-250,3275),(3250,-635,1450)),1,0,117⟩
/-- Rotation entry 3358 in the panel certificates modulo 241. -/
noncomputable def e241x3358 : Entry :=
  ⟨((2770,-2210,715),(-2210,-2165,1870),(715,1870,3010)),1,0,172⟩
/-- Rotation entry 3359 in the panel certificates modulo 241. -/
noncomputable def e241x3359 : Entry :=
  ⟨((-1150,650,3365),(-1675,2990,-1150),(-2990,-1925,-650)),1,0,218⟩
/-- Rotation entry 3360 in the panel certificates modulo 241. -/
noncomputable def e241x3360 : Entry := ⟨((-3240,1440,705),(-300,1017,-3456),(1575,3156,792)),0,6,30⟩
/-- Rotation entry 3361 in the panel certificates modulo 241. -/
noncomputable def e241x3361 : Entry :=
  ⟨((300,2961,2052),(-2700,1548,-1839),(2385,1380,-2340)),0,6,70⟩
/-- Rotation entry 3362 in the panel certificates modulo 241. -/
noncomputable def e241x3362 : Entry :=
  ⟨((2535,2268,-1224),(-2340,2745,240),(1080,624,3393)),0,6,186⟩
/-- Rotation entry 3363 in the panel certificates modulo 241. -/
noncomputable def e241x3363 : Entry :=
  ⟨((1435,2890,1630),(3310,-1370,-485),(230,1685,-3190)),1,0,81⟩
/-- Rotation entry 3364 in the panel certificates modulo 241. -/
noncomputable def e241x3364 : Entry := ⟨((490,3490,805),(2510,245,-2590),(2555,-910,2390)),1,0,93⟩
/-- Rotation entry 3365 in the panel certificates modulo 241. -/
noncomputable def e241x3365 : Entry := ⟨((250,-3275,1510),(3550,490,475),(-635,1450,3250)),1,0,103⟩
/-- Rotation entry 3366 in the panel certificates modulo 241. -/
noncomputable def e241x3366 : Entry := ⟨((245,-2590,2510),(-910,2390,2555),(3490,805,490)),1,0,113⟩
/-- Rotation entry 3367 in the panel certificates modulo 241. -/
noncomputable def e241x3367 : Entry := ⟨((965,3470,-310),(610,-485,-3530),(3430,-890,715)),1,0,144⟩
/-- Rotation entry 3368 in the panel certificates modulo 241. -/
noncomputable def e241x3368 : Entry :=
  ⟨((1925,650,2990),(650,3365,-1150),(2990,-1150,-1675)),1,0,221⟩
/-- Rotation entry 3369 in the panel certificates modulo 241. -/
noncomputable def e241x3369 : Entry := ⟨((1370,2890,1685),(-3310,1435,230),(485,1630,-3190)),3,0,16⟩
/-- Rotation entry 3370 in the panel certificates modulo 241. -/
noncomputable def e241x3370 : Entry := ⟨((2590,-1285,2170),(2485,770,-2510),(430,3290,1435)),3,0,30⟩
/-- Rotation entry 3371 in the panel certificates modulo 241. -/
noncomputable def e241x3371 : Entry :=
  ⟨((-1010,2150,2725),(1150,2885,-1850),(-3275,350,-1490)),3,0,32⟩
/-- Rotation entry 3372 in the panel certificates modulo 241. -/
noncomputable def e241x3372 : Entry :=
  ⟨((-1630,3190,485),(-1435,-230,-3310),(2890,1685,-1370)),3,0,37⟩
/-- Rotation entry 3373 in the panel certificates modulo 241. -/
noncomputable def e241x3373 : Entry := ⟨((-190,190,3605),(-3610,-5,-190),(5,3610,-190)),3,0,43⟩
/-- Rotation entry 3374 in the panel certificates modulo 241. -/
noncomputable def e241x3374 : Entry :=
  ⟨((1490,-350,3275),(-2725,-2150,1010),(1850,-2885,-1150)),3,0,50⟩
/-- Rotation entry 3375 in the panel certificates modulo 241. -/
noncomputable def e241x3375 : Entry :=
  ⟨((-1595,590,3190),(1210,-3190,1195),(-3010,-1595,-1210)),3,0,58⟩
/-- Rotation entry 3376 in the panel certificates modulo 241. -/
noncomputable def e241x3376 : Entry :=
  ⟨((-2330,2315,1510),(-2485,-890,-2470),(-1210,-2630,2165)),3,0,81⟩
/-- Rotation entry 3377 in the panel certificates modulo 241. -/
noncomputable def e241x3377 : Entry :=
  ⟨((610,-910,3445),(-2795,-2290,-110),(-2210,2645,1090)),3,0,88⟩
/-- Rotation entry 3378 in the panel certificates modulo 241. -/
noncomputable def e241x3378 : Entry :=
  ⟨((-1570,-965,3110),(-1835,-2590,-1730),(2690,-2330,635)),3,0,89⟩
/-- Rotation entry 3379 in the panel certificates modulo 241. -/
noncomputable def e241x3379 : Entry :=
  ⟨((1850,2725,1490),(1150,1010,-3275),(2885,-2150,350)),3,0,93⟩
/-- Rotation entry 3380 in the panel certificates modulo 241. -/
noncomputable def e241x3380 : Entry :=
  ⟨((1285,3290,-770),(-2590,430,-2485),(-2170,1435,2510)),3,0,103⟩
/-- Rotation entry 3381 in the panel certificates modulo 241. -/
noncomputable def e241x3381 : Entry :=
  ⟨((1070,-2165,2690),(-1490,-2830,-1685),(-3115,610,1730)),3,0,106⟩
/-- Rotation entry 3382 in the panel certificates modulo 241. -/
noncomputable def e241x3382 : Entry := ⟨((-485,3530,610),(3470,310,965),(-890,-715,3430)),3,0,109⟩
/-- Rotation entry 3383 in the panel certificates modulo 241. -/
noncomputable def e241x3383 : Entry :=
  ⟨((155,3610,110),(-1190,155,-3410),(3410,-110,-1195)),3,0,112⟩
/-- Rotation entry 3384 in the panel certificates modulo 241. -/
noncomputable def e241x3384 : Entry := ⟨((3430,-715,-890),(-610,-3530,485),(965,310,3470)),3,0,136⟩
/-- Rotation entry 3385 in the panel certificates modulo 241. -/
noncomputable def e241x3385 : Entry :=
  ⟨((-590,-1210,3355),(1045,-3310,-1010),(-3410,-805,-890)),3,0,144⟩
/-- Rotation entry 3386 in the panel certificates modulo 241. -/
noncomputable def e241x3386 : Entry := ⟨((-635,-1450,3250),(3550,-490,475),(250,3275,1510)),3,0,152⟩
/-- Rotation entry 3387 in the panel certificates modulo 241. -/
noncomputable def e241x3387 : Entry :=
  ⟨((805,3410,-890),(3310,-1045,-1010),(1210,590,3355)),3,0,155⟩
/-- Rotation entry 3388 in the panel certificates modulo 241. -/
noncomputable def e241x3388 : Entry :=
  ⟨((1835,1210,2870),(3110,-530,-1765),(170,-3365,1310)),3,0,162⟩
/-- Rotation entry 3389 in the panel certificates modulo 241. -/
noncomputable def e241x3389 : Entry :=
  ⟨((-2390,2555,910),(-805,490,-3490),(2590,2510,-245)),3,0,172⟩
/-- Rotation entry 3390 in the panel certificates modulo 241. -/
noncomputable def e241x3390 : Entry :=
  ⟨((1765,-2770,1510),(-2290,-2315,-1570),(-2170,190,2885)),3,0,185⟩
/-- Rotation entry 3391 in the panel certificates modulo 241. -/
noncomputable def e241x3391 : Entry :=
  ⟨((1730,3115,-610),(2690,-1070,2165),(-1685,1490,2830)),3,0,186⟩
/-- Rotation entry 3392 in the panel certificates modulo 241. -/
noncomputable def e241x3392 : Entry :=
  ⟨((2590,-790,2395),(2155,-1090,-2690),(-1310,-3355,310)),3,0,188⟩
/-- Rotation entry 3393 in the panel certificates modulo 241. -/
noncomputable def e241x3393 : Entry :=
  ⟨((155,-1490,3290),(-2410,2410,1205),(2690,2245,890)),3,0,194⟩
/-- Rotation entry 3394 in the panel certificates modulo 241. -/
noncomputable def e241x3394 : Entry :=
  ⟨((790,-2395,2590),(-1090,-2690,-2155),(3355,-310,-1310)),3,0,205⟩
/-- Rotation entry 3395 in the panel certificates modulo 241. -/
noncomputable def e241x3395 : Entry :=
  ⟨((-1150,1675,2990),(650,-2990,1925),(3365,1150,650)),3,0,212⟩
/-- Rotation entry 3396 in the panel certificates modulo 241. -/
noncomputable def e241x3396 : Entry := ⟨((3470,-890,485),(310,-715,-3530),(965,3430,-610)),3,0,216⟩
/-- Rotation entry 3397 in the panel certificates modulo 241. -/
noncomputable def e241x3397 : Entry :=
  ⟨((2690,-1730,1685),(-1070,-3115,-1490),(2165,610,-2830)),3,0,218⟩
/-- Rotation entry 3398 in the panel certificates modulo 241. -/
noncomputable def e241x3398 : Entry :=
  ⟨((2340,-2535,1080),(-2745,-2268,624),(-240,1224,3393)),0,6,13⟩
/-- Rotation entry 3399 in the panel certificates modulo 241. -/
noncomputable def e241x3399 : Entry :=
  ⟨((2385,468,2676),(-2340,-1455,2340),(1380,-3276,-657)),0,6,36⟩
/-- Rotation entry 3400 in the panel certificates modulo 241. -/
noncomputable def e241x3400 : Entry :=
  ⟨((1440,-705,3240),(2745,-1728,-1596),(1860,3096,-153)),0,6,55⟩
/-- Rotation entry 3401 in the panel certificates modulo 241. -/
noncomputable def e241x3401 : Entry :=
  ⟨((-1440,-1017,3156),(705,-3456,-792),(-3240,-300,-1575)),0,6,80⟩
/-- Rotation entry 3402 in the panel certificates modulo 241. -/
noncomputable def e241x3402 : Entry := ⟨((540,-273,3564),(3540,540,-495),(495,-3564,-348)),0,6,85⟩
/-- Rotation entry 3403 in the panel certificates modulo 241. -/
noncomputable def e241x3403 : Entry :=
  ⟨((-3015,1920,540),(540,1728,-3129),(1920,2529,1728)),0,6,113⟩
/-- Rotation entry 3404 in the panel certificates modulo 241. -/
noncomputable def e241x3404 : Entry :=
  ⟨((1440,-159,3312),(3015,-1440,-1380),(1380,3312,-441)),0,6,117⟩
/-- Rotation entry 3405 in the panel certificates modulo 241. -/
noncomputable def e241x3405 : Entry :=
  ⟨((-3015,-540,1920),(1920,-1728,2529),(540,3129,1728)),0,6,121⟩
/-- Rotation entry 3406 in the panel certificates modulo 241. -/
noncomputable def e241x3406 : Entry :=
  ⟨((-2265,-504,2772),(-1260,-3000,-1575),(2520,-1953,1704)),0,6,129⟩
/-- Rotation entry 3407 in the panel certificates modulo 241. -/
noncomputable def e241x3407 : Entry := ⟨((540,495,3540),(3345,-1332,-324),(1260,3324,-657)),0,6,140⟩
/-- Rotation entry 3408 in the panel certificates modulo 241. -/
noncomputable def e241x3408 : Entry :=
  ⟨((1860,-495,3060),(2385,2508,-1044),(-1980,2556,1617)),0,6,146⟩
/-- Rotation entry 3409 in the panel certificates modulo 241. -/
noncomputable def e241x3409 : Entry :=
  ⟨((-2385,1044,2508),(1980,-1617,2556),(1860,3060,495)),0,6,147⟩
/-- Rotation entry 3410 in the panel certificates modulo 241. -/
noncomputable def e241x3410 : Entry :=
  ⟨((-225,-1968,3024),(-3600,324,-57),(-240,-3015,-1980)),0,6,155⟩
/-- Rotation entry 3411 in the panel certificates modulo 241. -/
noncomputable def e241x3411 : Entry := ⟨((3540,72,729),(135,-3600,-300),(720,321,-3528)),0,6,187⟩
/-- Rotation entry 3412 in the panel certificates modulo 241. -/
noncomputable def e241x3412 : Entry :=
  ⟨((2400,-1728,2079),(135,-2700,-2400),(-2700,-1671,1728)),0,6,189⟩
/-- Rotation entry 3413 in the panel certificates modulo 241. -/
noncomputable def e241x3413 : Entry :=
  ⟨((-135,-2700,2400),(-1920,2088,2241),(3060,1191,1512)),0,6,206⟩
/-- Rotation entry 3414 in the panel certificates modulo 241. -/
noncomputable def e241x3414 : Entry :=
  ⟨((1785,2880,1260),(-2880,2079,-672),(-1260,-672,3321)),0,6,220⟩
/-- Rotation entry 3415 in the panel certificates modulo 241. -/
noncomputable def e241x3415 : Entry :=
  ⟨((-1435,1334,3038),(-3310,-805,-1210),(230,-3262,1541)),1,6,30⟩
/-- Rotation entry 3416 in the panel certificates modulo 241. -/
noncomputable def e241x3416 : Entry :=
  ⟨((-1260,3375,-300),(3000,1260,1575),(-1575,-300,3240)),0,0,78⟩
/-- Rotation entry 3417 in the panel certificates modulo 241. -/
noncomputable def e241x3417 : Entry :=
  ⟨((-240,1980,3015),(-2745,1860,-1440),(-2340,-2385,1380)),0,0,104⟩
/-- Rotation entry 3418 in the panel certificates modulo 241. -/
noncomputable def e241x3418 : Entry :=
  ⟨((3410,155,1190),(1195,-110,-3410),(-110,3610,-155)),1,0,157⟩
/-- Rotation entry 3419 in the panel certificates modulo 241. -/
noncomputable def e241x3419 : Entry :=
  ⟨((-1210,2630,2165),(-2485,890,-2470),(2330,2315,-1510)),1,0,159⟩
/-- Rotation entry 3420 in the panel certificates modulo 241. -/
noncomputable def e241x3420 : Entry :=
  ⟨((350,2885,2150),(-1490,-1850,2725),(-3275,1150,-1010)),1,0,177⟩
/-- Rotation entry 3421 in the panel certificates modulo 241. -/
noncomputable def e241x3421 : Entry := ⟨((-3275,250,1510),(-1450,635,-3250),(490,3550,475)),1,0,186⟩
/-- Rotation entry 3422 in the panel certificates modulo 241. -/
noncomputable def e241x3422 : Entry :=
  ⟨((2265,-504,2772),(1260,-3000,-1575),(-2520,-1953,1704)),0,6,132⟩
/-- Rotation entry 3423 in the panel certificates modulo 241. -/
noncomputable def e241x3423 : Entry := ⟨((-3600,327,-36),(-240,-2340,2745),(225,2736,2352)),0,6,135⟩
/-- Rotation entry 3424 in the panel certificates modulo 241. -/
noncomputable def e241x3424 : Entry := ⟨((-2410,-2410,1205),(-2410,2651,482),(1205,482,3374)),1,6,0⟩
/-- Rotation entry 3425 in the panel certificates modulo 241. -/
noncomputable def e241x3425 : Entry :=
  ⟨((-2410,2651,482),(-1205,-482,-3374),(-2410,-2410,1205)),1,6,0⟩
/-- Rotation entry 3426 in the panel certificates modulo 241. -/
noncomputable def e241x3426 : Entry :=
  ⟨((-540,1260,3345),(2520,-2265,1260),(-2535,-2520,540)),0,0,47⟩
/-- Rotation entry 3427 in the panel certificates modulo 241. -/
noncomputable def e241x3427 : Entry := ⟨((0,1800,3135),(0,-3135,1800),(-3615,0,0)),0,0,66⟩
/-- Rotation entry 3428 in the panel certificates modulo 241. -/
noncomputable def e241x3428 : Entry :=
  ⟨((240,1980,3015),(2745,1860,-1440),(2340,-2385,1380)),0,0,109⟩
/-- Rotation entry 3429 in the panel certificates modulo 241. -/
noncomputable def e241x3429 : Entry :=
  ⟨((-2340,2385,1380),(2745,1860,1440),(-240,-1980,3015)),0,0,151⟩
/-- Rotation entry 3430 in the panel certificates modulo 241. -/
noncomputable def e241x3430 : Entry :=
  ⟨((1260,-1785,2880),(-3060,720,1785),(-1455,-3060,-1260)),0,0,211⟩
/-- Rotation entry 3431 in the panel certificates modulo 241. -/
noncomputable def e241x3431 : Entry :=
  ⟨((-1010,890,3355),(1045,3410,-590),(-3310,805,-1210)),3,0,28⟩
/-- Rotation entry 3432 in the panel certificates modulo 241. -/
noncomputable def e241x3432 : Entry :=
  ⟨((-1150,-2885,1850),(-3275,350,-1490),(-1010,2150,2725)),3,0,32⟩
/-- Rotation entry 3433 in the panel certificates modulo 241. -/
noncomputable def e241x3433 : Entry :=
  ⟨((-2165,2210,1870),(-1870,715,-3010),(-2210,-2770,715)),3,0,92⟩
/-- Rotation entry 3434 in the panel certificates modulo 241. -/
noncomputable def e241x3434 : Entry :=
  ⟨((-3115,610,1730),(-1490,-2830,-1685),(1070,-2165,2690)),3,0,106⟩
/-- Rotation entry 3435 in the panel certificates modulo 241. -/
noncomputable def e241x3435 : Entry :=
  ⟨((1570,2315,2290),(1510,-2770,1765),(2885,190,-2170)),3,0,141⟩
/-- Rotation entry 3436 in the panel certificates modulo 241. -/
noncomputable def e241x3436 : Entry := ⟨((2510,-875,2450),(875,3490,350),(-2450,350,2635)),3,0,149⟩
/-- Rotation entry 3437 in the panel certificates modulo 241. -/
noncomputable def e241x3437 : Entry :=
  ⟨((3365,1210,530),(-170,1835,-3110),(-1310,2870,1765)),3,0,177⟩
/-- Rotation entry 3438 in the panel certificates modulo 241. -/
noncomputable def e241x3438 : Entry :=
  ⟨((155,-1490,3290),(-2410,2410,1205),(-2690,-2245,-890)),3,0,194⟩
/-- Rotation entry 3439 in the panel certificates modulo 241. -/
noncomputable def e241x3439 : Entry := ⟨((-2510,2555,490),(245,910,-3490),(2590,2390,805)),3,0,204⟩
/-- Rotation entry 3440 in the panel certificates modulo 241. -/
noncomputable def e241x3440 : Entry :=
  ⟨((-3445,1090,110),(-610,-2210,2795),(910,2645,2290)),3,0,209⟩
/-- Rotation entry 3441 in the panel certificates modulo 241. -/
noncomputable def e241x3441 : Entry := ⟨((540,3432,999),(-2535,1080,-2340),(2520,351,-2568)),0,6,38⟩
/-- Rotation entry 3442 in the panel certificates modulo 241. -/
noncomputable def e241x3442 : Entry :=
  ⟨((-240,-2340,2745),(-225,-2736,-2352),(-3600,327,-36)),0,6,135⟩
/-- Rotation entry 3443 in the panel certificates modulo 241. -/
noncomputable def e241x3443 : Entry :=
  ⟨((2700,-1671,1728),(2400,1728,-2079),(-135,-2700,-2400)),0,6,192⟩
/-- Rotation entry 3444 in the panel certificates modulo 241. -/
noncomputable def e241x3444 : Entry :=
  ⟨((-2410,-482,2651),(1205,-3374,482),(-2410,-1205,-2410)),3,6,0⟩
/-- Rotation entry 3445 in the panel certificates modulo 241. -/
noncomputable def e241x3445 : Entry := ⟨((3374,482,1205),(482,2651,-2410),(1205,-2410,-2410)),1,1,0⟩
/-- Rotation entry 3446 in the panel certificates modulo 241. -/
noncomputable def e241x3446 : Entry :=
  ⟨((1205,-2410,2410),(3374,482,-1205),(-482,-2651,-2410)),2,1,0⟩
/-- Rotation entry 3447 in the panel certificates modulo 241. -/
noncomputable def e241x3447 : Entry :=
  ⟨((-2651,482,2410),(-2410,-1205,-2410),(-482,3374,-1205)),3,1,0⟩
/-- Rotation entry 3448 in the panel certificates modulo 241. -/
noncomputable def e241x3448 : Entry :=
  ⟨((-2410,-1205,2410),(-2651,482,-2410),(-482,3374,1205)),4,1,0⟩
/-- Rotation entry 3449 in the panel certificates modulo 241. -/
noncomputable def e241x3449 : Entry := ⟨((-1920,540,3015),(3060,495,1860),(-135,3540,-720)),0,0,172⟩
/-- Rotation entry 3450 in the panel certificates modulo 241. -/
noncomputable def e241x3450 : Entry := ⟨((-135,2700,2400),(300,-2385,2700),(3600,300,-135)),0,0,189⟩
/-- Rotation entry 3451 in the panel certificates modulo 241. -/
noncomputable def e241x3451 : Entry :=
  ⟨((2795,-110,2290),(610,-3445,-910),(-2210,-1090,2645)),4,0,84⟩
/-- Rotation entry 3452 in the panel certificates modulo 241. -/
noncomputable def e241x3452 : Entry :=
  ⟨((190,-2170,2885),(2770,-1765,-1510),(2315,2290,1570)),4,0,104⟩
/-- Rotation entry 3453 in the panel certificates modulo 241. -/
noncomputable def e241x3453 : Entry :=
  ⟨((-3550,490,475),(-250,-3275,1510),(-635,-1450,-3250)),4,0,110⟩
/-- Rotation entry 3454 in the panel certificates modulo 241. -/
noncomputable def e241x3454 : Entry :=
  ⟨((-610,-1730,3115),(-2830,-1685,-1490),(2165,-2690,-1070)),4,0,125⟩
/-- Rotation entry 3455 in the panel certificates modulo 241. -/
noncomputable def e241x3455 : Entry :=
  ⟨((1510,2315,2330),(2470,890,-2485),(-2165,2630,-1210)),4,0,132⟩
/-- Rotation entry 3456 in the panel certificates modulo 241. -/
noncomputable def e241x3456 : Entry :=
  ⟨((-1835,-2590,1730),(2690,-2330,-635),(1570,965,3110)),4,0,171⟩
/-- Rotation entry 3457 in the panel certificates modulo 241. -/
noncomputable def e241x3457 : Entry :=
  ⟨((1675,2990,-1150),(1150,650,3365),(-2990,1925,650)),4,0,219⟩
/-- Rotation entry 3458 in the panel certificates modulo 241. -/
noncomputable def e241x3458 : Entry := ⟨((1440,2169,2508),(1080,-2892,1881),(3135,0,-1800)),0,6,3⟩
/-- Rotation entry 3459 in the panel certificates modulo 241. -/
noncomputable def e241x3459 : Entry := ⟨((1080,1881,2892),(3135,-1800,0),(-1440,-2508,2169)),0,6,4⟩
/-- Rotation entry 3460 in the panel certificates modulo 241. -/
noncomputable def e241x3460 : Entry :=
  ⟨((-2265,-2520,1260),(2520,-1089,2352),(-1260,2352,2439)),0,6,6⟩
/-- Rotation entry 3461 in the panel certificates modulo 241. -/
noncomputable def e241x3461 : Entry :=
  ⟨((-1260,3345,540),(-3375,-1188,-516),(-300,-684,3537)),0,6,8⟩
/-- Rotation entry 3462 in the panel certificates modulo 241. -/
noncomputable def e241x3462 : Entry := ⟨((-3375,1188,516),(300,-684,3537),(1260,3345,540)),0,6,9⟩
/-- Rotation entry 3463 in the panel certificates modulo 241. -/
noncomputable def e241x3463 : Entry :=
  ⟨((-2520,-1089,2352),(2265,-2520,1260),(-1260,-2352,-2439)),0,6,11⟩
/-- Rotation entry 3464 in the panel certificates modulo 241. -/
noncomputable def e241x3464 : Entry :=
  ⟨((-240,1224,3393),(-2745,-2268,624),(2340,-2535,1080)),0,6,13⟩
/-- Rotation entry 3465 in the panel certificates modulo 241. -/
noncomputable def e241x3465 : Entry :=
  ⟨((-2385,1380,-2340),(2700,1548,-1839),(-300,2961,2052)),0,6,71⟩
/-- Rotation entry 3466 in the panel certificates modulo 241. -/
noncomputable def e241x3466 : Entry := ⟨((240,2745,2340),(3600,-36,-327),(-225,2352,-2736)),0,6,143⟩
/-- Rotation entry 3467 in the panel certificates modulo 241. -/
noncomputable def e241x3467 : Entry :=
  ⟨((1785,-1260,2880),(-1260,-3321,-672),(-2880,672,2079)),0,6,216⟩
/-- Rotation entry 3468 in the panel certificates modulo 241. -/
noncomputable def e241x3468 : Entry := ⟨((3375,828,996),(300,-3204,1647),(-1260,1455,3060)),0,6,222⟩
/-- Rotation entry 3469 in the panel certificates modulo 241. -/
noncomputable def e241x3469 : Entry :=
  ⟨((495,3156,1692),(1860,1233,-2844),(3060,-1260,1455)),0,6,226⟩
/-- Rotation entry 3470 in the panel certificates modulo 241. -/
noncomputable def e241x3470 : Entry :=
  ⟨((-2635,2254,-1022),(-2170,-2822,-629),(1190,-155,-3410)),4,6,150⟩
/-- Rotation entry 3471 in the panel certificates modulo 241. -/
noncomputable def e241x3471 : Entry :=
  ⟨((2315,1570,2290),(1510,-3214,677),(-2330,-523,2714)),4,6,154⟩
/-- Rotation entry 3472 in the panel certificates modulo 241. -/
noncomputable def e241x3472 : Entry :=
  ⟨((1260,3375,-300),(-3000,1260,1575),(1575,-300,3240)),0,0,79⟩
/-- Rotation entry 3473 in the panel certificates modulo 241. -/
noncomputable def e241x3473 : Entry :=
  ⟨((1210,2630,2165),(2485,890,-2470),(-2330,2315,-1510)),4,0,162⟩
/-- Rotation entry 3474 in the panel certificates modulo 241. -/
noncomputable def e241x3474 : Entry :=
  ⟨((-350,2885,2150),(1490,-1850,2725),(3275,1150,-1010)),4,0,172⟩
/-- Rotation entry 3475 in the panel certificates modulo 241. -/
noncomputable def e241x3475 : Entry :=
  ⟨((-2770,-2210,715),(2210,-2165,1870),(-715,1870,3010)),4,0,177⟩
/-- Rotation entry 3476 in the panel certificates modulo 241. -/
noncomputable def e241x3476 : Entry := ⟨((3275,250,1510),(1450,635,-3250),(-490,3550,475)),4,0,179⟩
/-- Rotation entry 3477 in the panel certificates modulo 241. -/
noncomputable def e241x3477 : Entry :=
  ⟨((-1925,650,2990),(-650,3365,-1150),(-2990,-1150,-1675)),4,0,216⟩
/-- Rotation entry 3478 in the panel certificates modulo 241. -/
noncomputable def e241x3478 : Entry :=
  ⟨((1150,650,3365),(1675,2990,-1150),(2990,-1925,-650)),4,0,219⟩
/-- Rotation entry 3479 in the panel certificates modulo 241. -/
noncomputable def e241x3479 : Entry :=
  ⟨((-300,2961,2052),(2700,1548,-1839),(-2385,1380,-2340)),0,6,71⟩
/-- Rotation entry 3480 in the panel certificates modulo 241. -/
noncomputable def e241x3480 : Entry := ⟨((3600,327,-36),(240,-2340,2745),(-225,2736,2352)),0,6,150⟩
/-- Rotation entry 3481 in the panel certificates modulo 241. -/
noncomputable def e241x3481 : Entry := ⟨((2410,-2410,1205),(2410,2651,482),(-1205,482,3374)),4,6,0⟩
/-- Rotation entry 3482 in the panel certificates modulo 241. -/
noncomputable def e241x3482 : Entry :=
  ⟨((-3000,1260,1575),(1260,3375,-300),(-1575,300,-3240)),0,0,79⟩
/-- Rotation entry 3483 in the panel certificates modulo 241. -/
noncomputable def e241x3483 : Entry := ⟨((-3610,85,-170),(85,-2170,-2890),(-170,-2890,2165)),4,0,9⟩
/-- Rotation entry 3484 in the panel certificates modulo 241. -/
noncomputable def e241x3484 : Entry :=
  ⟨((-475,3550,490),(1510,-250,3275),(-3250,-635,1450)),4,0,120⟩
/-- Rotation entry 3485 in the panel certificates modulo 241. -/
noncomputable def e241x3485 : Entry := ⟨((3240,1440,705),(300,1017,-3456),(-1575,3156,792)),0,6,27⟩
/-- Rotation entry 3486 in the panel certificates modulo 241. -/
noncomputable def e241x3486 : Entry :=
  ⟨((-2400,2241,1512),(2700,2088,1191),(-135,1920,-3060)),0,6,174⟩
/-- Rotation entry 3487 in the panel certificates modulo 241. -/
noncomputable def e241x3487 : Entry :=
  ⟨((-2535,2268,-1224),(2340,2745,240),(-1080,624,3393)),0,6,179⟩
/-- Rotation entry 3488 in the panel certificates modulo 241. -/
noncomputable def e241x3488 : Entry :=
  ⟨((-1370,2890,1685),(3310,1435,230),(-485,1630,-3190)),2,0,13⟩
/-- Rotation entry 3489 in the panel certificates modulo 241. -/
noncomputable def e241x3489 : Entry :=
  ⟨((1010,2150,2725),(-1150,2885,-1850),(3275,350,-1490)),2,0,25⟩
/-- Rotation entry 3490 in the panel certificates modulo 241. -/
noncomputable def e241x3490 : Entry :=
  ⟨((-2590,-1285,2170),(-2485,770,-2510),(-430,3290,1435)),2,0,27⟩
/-- Rotation entry 3491 in the panel certificates modulo 241. -/
noncomputable def e241x3491 : Entry := ⟨((190,190,3605),(3610,-5,-190),(-5,3610,-190)),2,0,38⟩
/-- Rotation entry 3492 in the panel certificates modulo 241. -/
noncomputable def e241x3492 : Entry :=
  ⟨((1630,3190,485),(1435,-230,-3310),(-2890,1685,-1370)),2,0,44⟩
/-- Rotation entry 3493 in the panel certificates modulo 241. -/
noncomputable def e241x3493 : Entry :=
  ⟨((-1490,-350,3275),(2725,-2150,1010),(-1850,-2885,-1150)),2,0,55⟩
/-- Rotation entry 3494 in the panel certificates modulo 241. -/
noncomputable def e241x3494 : Entry :=
  ⟨((1595,590,3190),(-1210,-3190,1195),(3010,-1595,-1210)),2,0,63⟩
/-- Rotation entry 3495 in the panel certificates modulo 241. -/
noncomputable def e241x3495 : Entry :=
  ⟨((2330,2315,1510),(2485,-890,-2470),(1210,-2630,2165)),2,0,76⟩
/-- Rotation entry 3496 in the panel certificates modulo 241. -/
noncomputable def e241x3496 : Entry :=
  ⟨((1570,-965,3110),(1835,-2590,-1730),(-2690,-2330,635)),2,0,84⟩
/-- Rotation entry 3497 in the panel certificates modulo 241. -/
noncomputable def e241x3497 : Entry :=
  ⟨((-610,-910,3445),(2795,-2290,-110),(2210,2645,1090)),2,0,85⟩
/-- Rotation entry 3498 in the panel certificates modulo 241. -/
noncomputable def e241x3498 : Entry :=
  ⟨((-1850,2725,1490),(-1150,1010,-3275),(-2885,-2150,350)),2,0,96⟩
/-- Rotation entry 3499 in the panel certificates modulo 241. -/
noncomputable def e241x3499 : Entry := ⟨((485,3530,610),(-3470,310,965),(890,-715,3430)),2,0,104⟩
/-- Rotation entry 3500 in the panel certificates modulo 241. -/
noncomputable def e241x3500 : Entry :=
  ⟨((-1070,-2165,2690),(1490,-2830,-1685),(3115,610,1730)),2,0,107⟩
/-- Rotation entry 3501 in the panel certificates modulo 241. -/
noncomputable def e241x3501 : Entry :=
  ⟨((-1285,3290,-770),(2590,430,-2485),(2170,1435,2510)),2,0,110⟩
/-- Rotation entry 3502 in the panel certificates modulo 241. -/
noncomputable def e241x3502 : Entry :=
  ⟨((-155,3610,110),(1190,155,-3410),(-3410,-110,-1195)),2,0,125⟩
/-- Rotation entry 3503 in the panel certificates modulo 241. -/
noncomputable def e241x3503 : Entry :=
  ⟨((590,-1210,3355),(-1045,-3310,-1010),(3410,-805,-890)),2,0,141⟩
/-- Rotation entry 3504 in the panel certificates modulo 241. -/
noncomputable def e241x3504 : Entry := ⟨((-3430,-715,-890),(610,-3530,485),(-965,310,3470)),2,0,149⟩
/-- Rotation entry 3505 in the panel certificates modulo 241. -/
noncomputable def e241x3505 : Entry :=
  ⟨((-805,3410,-890),(-3310,-1045,-1010),(-1210,590,3355)),2,0,154⟩
/-- Rotation entry 3506 in the panel certificates modulo 241. -/
noncomputable def e241x3506 : Entry :=
  ⟨((635,-1450,3250),(-3550,-490,475),(-250,3275,1510)),2,0,157⟩
/-- Rotation entry 3507 in the panel certificates modulo 241. -/
noncomputable def e241x3507 : Entry :=
  ⟨((-1835,1210,2870),(-3110,-530,-1765),(-170,-3365,1310)),2,0,159⟩
/-- Rotation entry 3508 in the panel certificates modulo 241. -/
noncomputable def e241x3508 : Entry := ⟨((2390,2555,910),(805,490,-3490),(-2590,2510,-245)),2,0,177⟩
/-- Rotation entry 3509 in the panel certificates modulo 241. -/
noncomputable def e241x3509 : Entry :=
  ⟨((-1730,3115,-610),(-2690,-1070,2165),(1685,1490,2830)),2,0,179⟩
/-- Rotation entry 3510 in the panel certificates modulo 241. -/
noncomputable def e241x3510 : Entry :=
  ⟨((-1765,-2770,1510),(2290,-2315,-1570),(2170,190,2885)),2,0,180⟩
/-- Rotation entry 3511 in the panel certificates modulo 241. -/
noncomputable def e241x3511 : Entry :=
  ⟨((-155,-1490,3290),(2410,2410,1205),(-2690,2245,890)),2,0,187⟩
/-- Rotation entry 3512 in the panel certificates modulo 241. -/
noncomputable def e241x3512 : Entry :=
  ⟨((-2590,-790,2395),(-2155,-1090,-2690),(1310,-3355,310)),2,0,193⟩
/-- Rotation entry 3513 in the panel certificates modulo 241. -/
noncomputable def e241x3513 : Entry :=
  ⟨((-790,-2395,2590),(1090,-2690,-2155),(-3355,-310,-1310)),2,0,208⟩
/-- Rotation entry 3514 in the panel certificates modulo 241. -/
noncomputable def e241x3514 : Entry :=
  ⟨((1150,1675,2990),(-650,-2990,1925),(-3365,1150,650)),2,0,213⟩
/-- Rotation entry 3515 in the panel certificates modulo 241. -/
noncomputable def e241x3515 : Entry :=
  ⟨((-2690,-1730,1685),(1070,-3115,-1490),(-2165,610,-2830)),2,0,219⟩
/-- Rotation entry 3516 in the panel certificates modulo 241. -/
noncomputable def e241x3516 : Entry :=
  ⟨((-3470,-890,485),(-310,-715,-3530),(-965,3430,-610)),2,0,221⟩
/-- Rotation entry 3517 in the panel certificates modulo 241. -/
noncomputable def e241x3517 : Entry :=
  ⟨((-1435,2890,1630),(-3310,-1370,-485),(-230,1685,-3190)),4,0,76⟩
/-- Rotation entry 3518 in the panel certificates modulo 241. -/
noncomputable def e241x3518 : Entry :=
  ⟨((-490,3490,805),(-2510,245,-2590),(-2555,-910,2390)),4,0,96⟩
/-- Rotation entry 3519 in the panel certificates modulo 241. -/
noncomputable def e241x3519 : Entry := ⟨((-250,-3275,1510),(-3550,490,475),(635,1450,3250)),4,0,110⟩
/-- Rotation entry 3520 in the panel certificates modulo 241. -/
noncomputable def e241x3520 : Entry := ⟨((-245,-2590,2510),(910,2390,2555),(-3490,805,490)),4,0,124⟩
/-- Rotation entry 3521 in the panel certificates modulo 241. -/
noncomputable def e241x3521 : Entry :=
  ⟨((-965,3470,-310),(-610,-485,-3530),(-3430,-890,715)),4,0,141⟩
/-- Rotation entry 3522 in the panel certificates modulo 241. -/
noncomputable def e241x3522 : Entry :=
  ⟨((-2340,-2535,1080),(2745,-2268,624),(240,1224,3393)),0,6,16⟩
/-- Rotation entry 3523 in the panel certificates modulo 241. -/
noncomputable def e241x3523 : Entry :=
  ⟨((-2385,468,2676),(2340,-1455,2340),(-1380,-3276,-657)),0,6,45⟩
/-- Rotation entry 3524 in the panel certificates modulo 241. -/
noncomputable def e241x3524 : Entry :=
  ⟨((-1440,-705,3240),(-2745,-1728,-1596),(-1860,3096,-153)),0,6,50⟩
/-- Rotation entry 3525 in the panel certificates modulo 241. -/
noncomputable def e241x3525 : Entry :=
  ⟨((1440,-1017,3156),(-705,-3456,-792),(3240,-300,-1575)),0,6,77⟩
/-- Rotation entry 3526 in the panel certificates modulo 241. -/
noncomputable def e241x3526 : Entry :=
  ⟨((3015,-540,1920),(-1920,-1728,2529),(-540,3129,1728)),0,6,116⟩
/-- Rotation entry 3527 in the panel certificates modulo 241. -/
noncomputable def e241x3527 : Entry :=
  ⟨((3015,1920,540),(-540,1728,-3129),(-1920,2529,1728)),0,6,124⟩
/-- Rotation entry 3528 in the panel certificates modulo 241. -/
noncomputable def e241x3528 : Entry :=
  ⟨((2385,1044,2508),(-1980,-1617,2556),(-1860,3060,495)),0,6,138⟩
/-- Rotation entry 3529 in the panel certificates modulo 241. -/
noncomputable def e241x3529 : Entry :=
  ⟨((-1860,-495,3060),(-2385,2508,-1044),(1980,2556,1617)),0,6,139⟩
/-- Rotation entry 3530 in the panel certificates modulo 241. -/
noncomputable def e241x3530 : Entry :=
  ⟨((-540,495,3540),(-3345,-1332,-324),(-1260,3324,-657)),0,6,145⟩
/-- Rotation entry 3531 in the panel certificates modulo 241. -/
noncomputable def e241x3531 : Entry := ⟨((225,-1968,3024),(3600,324,-57),(240,-3015,-1980)),0,6,154⟩
/-- Rotation entry 3532 in the panel certificates modulo 241. -/
noncomputable def e241x3532 : Entry :=
  ⟨((-2400,-1728,2079),(-135,-2700,-2400),(2700,-1671,1728)),0,6,192⟩
/-- Rotation entry 3533 in the panel certificates modulo 241. -/
noncomputable def e241x3533 : Entry := ⟨((-3540,72,729),(-135,-3600,-300),(-720,321,-3528)),0,6,194⟩
/-- Rotation entry 3534 in the panel certificates modulo 241. -/
noncomputable def e241x3534 : Entry :=
  ⟨((135,-2700,2400),(1920,2088,2241),(-3060,1191,1512)),0,6,207⟩
/-- Rotation entry 3535 in the panel certificates modulo 241. -/
noncomputable def e241x3535 : Entry :=
  ⟨((-1785,2880,1260),(2880,2079,-672),(1260,-672,3321)),0,6,217⟩
/-- Rotation entry 3536 in the panel certificates modulo 241. -/
noncomputable def e241x3536 : Entry :=
  ⟨((1435,1334,3038),(3310,-805,-1210),(-230,-3262,1541)),4,6,27⟩
/-- Rotation entry 3537 in the panel certificates modulo 241. -/
noncomputable def e241x3537 : Entry := ⟨((2410,-1205,2410),(2651,482,-2410),(482,3374,1205)),1,4,0⟩
/-- Rotation entry 3538 in the panel certificates modulo 241. -/
noncomputable def e241x3538 : Entry := ⟨((2651,482,2410),(2410,-1205,-2410),(482,3374,-1205)),2,4,0⟩
/-- Rotation entry 3539 in the panel certificates modulo 241. -/
noncomputable def e241x3539 : Entry :=
  ⟨((-1205,-2410,2410),(-3374,482,-1205),(482,-2651,-2410)),3,4,0⟩
/-- Rotation entry 3540 in the panel certificates modulo 241. -/
noncomputable def e241x3540 : Entry :=
  ⟨((-3374,482,1205),(-482,2651,-2410),(-1205,-2410,-2410)),4,4,0⟩
/-- Rotation entry 3541 in the panel certificates modulo 241. -/
noncomputable def e241x3541 : Entry :=
  ⟨((2410,-482,2651),(-1205,-3374,482),(2410,-1205,-2410)),2,6,0⟩
/-- Rotation entry 3542 in the panel certificates modulo 241. -/
noncomputable def e241x3542 : Entry :=
  ⟨((-1260,-1785,2880),(3060,720,1785),(1455,-3060,-1260)),0,0,214⟩
/-- Rotation entry 3543 in the panel certificates modulo 241. -/
noncomputable def e241x3543 : Entry :=
  ⟨((1150,-2885,1850),(3275,350,-1490),(1010,2150,2725)),2,0,25⟩
/-- Rotation entry 3544 in the panel certificates modulo 241. -/
noncomputable def e241x3544 : Entry := ⟨((1010,890,3355),(-1045,3410,-590),(3310,805,-1210)),2,0,29⟩
/-- Rotation entry 3545 in the panel certificates modulo 241. -/
noncomputable def e241x3545 : Entry := ⟨((2165,2210,1870),(1870,715,-3010),(2210,-2770,715)),2,0,97⟩
/-- Rotation entry 3546 in the panel certificates modulo 241. -/
noncomputable def e241x3546 : Entry :=
  ⟨((3115,610,1730),(1490,-2830,-1685),(-1070,-2165,2690)),2,0,107⟩
/-- Rotation entry 3547 in the panel certificates modulo 241. -/
noncomputable def e241x3547 : Entry := ⟨((-2510,-875,2450),(-875,3490,350),(2450,350,2635)),2,0,136⟩
/-- Rotation entry 3548 in the panel certificates modulo 241. -/
noncomputable def e241x3548 : Entry :=
  ⟨((-1570,2315,2290),(-1510,-2770,1765),(-2885,190,-2170)),2,0,144⟩
/-- Rotation entry 3549 in the panel certificates modulo 241. -/
noncomputable def e241x3549 : Entry :=
  ⟨((-3365,1210,530),(170,1835,-3110),(1310,2870,1765)),2,0,172⟩
/-- Rotation entry 3550 in the panel certificates modulo 241. -/
noncomputable def e241x3550 : Entry :=
  ⟨((-155,-1490,3290),(2410,2410,1205),(2690,-2245,-890)),2,0,187⟩
/-- Rotation entry 3551 in the panel certificates modulo 241. -/
noncomputable def e241x3551 : Entry := ⟨((3445,1090,110),(610,-2210,2795),(-910,2645,2290)),2,0,204⟩
/-- Rotation entry 3552 in the panel certificates modulo 241. -/
noncomputable def e241x3552 : Entry := ⟨((2510,2555,490),(-245,910,-3490),(-2590,2390,805)),2,0,209⟩
/-- Rotation entry 3553 in the panel certificates modulo 241. -/
noncomputable def e241x3553 : Entry :=
  ⟨((-540,3432,999),(2535,1080,-2340),(-2520,351,-2568)),0,6,43⟩
/-- Rotation entry 3554 in the panel certificates modulo 241. -/
noncomputable def e241x3554 : Entry := ⟨((240,-2340,2745),(225,-2736,-2352),(3600,327,-36)),0,6,150⟩
/-- Rotation entry 3555 in the panel certificates modulo 241. -/
noncomputable def e241x3555 : Entry :=
  ⟨((-2700,-1671,1728),(-2400,1728,-2079),(135,-2700,-2400)),0,6,189⟩
/-- Rotation entry 3556 in the panel certificates modulo 241. -/
noncomputable def e241x3556 : Entry :=
  ⟨((1510,2330,2315),(-2470,2485,-890),(-2165,-1210,2630)),4,0,130⟩
/-- Rotation entry 3557 in the panel certificates modulo 241. -/
noncomputable def e241x3557 : Entry := ⟨((495,-348,3564),(3540,-495,-540),(540,3564,273)),0,6,84⟩
/-- Rotation entry 3558 in the panel certificates modulo 241. -/
noncomputable def e241x3558 : Entry :=
  ⟨((-2340,-2385,1380),(-1455,-468,-3276),(-2340,2676,657)),0,6,104⟩
/-- Rotation entry 3559 in the panel certificates modulo 241. -/
noncomputable def e241x3559 : Entry :=
  ⟨((-3015,-1380,1440),(-1380,-441,-3312),(-1440,3312,159)),0,6,125⟩
/-- Rotation entry 3560 in the panel certificates modulo 241. -/
noncomputable def e241x3560 : Entry :=
  ⟨((720,3519,408),(-1785,720,-3060),(3060,-408,-1881)),0,6,225⟩
/-- Rotation entry 3561 in the panel certificates modulo 241. -/
noncomputable def e241x3561 : Entry := ⟨((2485,2510,770),(-2330,2597,-946),(-1210,154,3403)),4,6,26⟩
/-- Rotation entry 3562 in the panel certificates modulo 241. -/
noncomputable def e241x3562 : Entry :=
  ⟨((-310,-2690,2395),(3355,-1090,-790),(1310,2155,2590)),4,0,225⟩
/-- Rotation entry 3563 in the panel certificates modulo 241. -/
noncomputable def e241x3563 : Entry :=
  ⟨((-2630,2165,-1210),(2315,1510,-2330),(890,2470,2485)),4,0,79⟩
/-- Rotation entry 3564 in the panel certificates modulo 241. -/
noncomputable def e241x3564 : Entry :=
  ⟨((-2745,-624,-2268),(240,3393,-1224),(-2340,1080,2535)),0,6,15⟩
/-- Rotation entry 3565 in the panel certificates modulo 241. -/
noncomputable def e241x3565 : Entry := ⟨((3374,482,-1205),(1205,-2410,2410),(482,2651,2410)),2,1,0⟩
/-- Rotation entry 3566 in the panel certificates modulo 241. -/
noncomputable def e241x3566 : Entry :=
  ⟨((2651,-482,-2410),(-482,3374,-1205),(2410,1205,2410)),3,1,0⟩
/-- Rotation entry 3567 in the panel certificates modulo 241. -/
noncomputable def e241x3567 : Entry := ⟨((0,3615,0),(-3135,0,1800),(-1800,0,-3135)),0,0,3⟩
/-- Rotation entry 3568 in the panel certificates modulo 241. -/
noncomputable def e241x3568 : Entry :=
  ⟨((2520,-540,-2535),(-1260,-3345,-540),(2265,-1260,2520)),0,0,9⟩
/-- Rotation entry 3569 in the panel certificates modulo 241. -/
noncomputable def e241x3569 : Entry :=
  ⟨((-1440,3135,-1080),(705,1440,3240),(3240,1080,-1185)),0,0,19⟩
/-- Rotation entry 3570 in the panel certificates modulo 241. -/
noncomputable def e241x3570 : Entry :=
  ⟨((1440,3135,-1080),(-705,1440,3240),(-3240,1080,-1185)),0,0,22⟩
/-- Rotation entry 3571 in the panel certificates modulo 241. -/
noncomputable def e241x3571 : Entry :=
  ⟨((-1080,2340,-2535),(-2340,1455,2340),(-2535,-2340,-1080)),0,0,46⟩
/-- Rotation entry 3572 in the panel certificates modulo 241. -/
noncomputable def e241x3572 : Entry := ⟨((3540,720,135),(-540,3015,-1920),(495,-1860,-3060)),0,0,93⟩
/-- Rotation entry 3573 in the panel certificates modulo 241. -/
noncomputable def e241x3573 : Entry :=
  ⟨((-1860,-2385,-1980),(2745,-2340,240),(1440,1380,-3015)),0,0,103⟩
/-- Rotation entry 3574 in the panel certificates modulo 241. -/
noncomputable def e241x3574 : Entry :=
  ⟨((-540,-495,-3540),(1920,-3060,135),(-3015,-1860,720)),0,0,140⟩
/-- Rotation entry 3575 in the panel certificates modulo 241. -/
noncomputable def e241x3575 : Entry :=
  ⟨((-3015,240,-1980),(1380,-2340,-2385),(1440,2745,-1860)),0,0,141⟩
/-- Rotation entry 3576 in the panel certificates modulo 241. -/
noncomputable def e241x3576 : Entry :=
  ⟨((540,-495,-3540),(-1920,-3060,135),(3015,-1860,720)),0,0,145⟩
/-- Rotation entry 3577 in the panel certificates modulo 241. -/
noncomputable def e241x3577 : Entry :=
  ⟨((240,-3015,-1980),(2340,-1380,2385),(-2745,-1440,1860)),0,0,154⟩
/-- Rotation entry 3578 in the panel certificates modulo 241. -/
noncomputable def e241x3578 : Entry :=
  ⟨((3540,720,-135),(495,-1860,3060),(540,-3015,-1920)),0,0,167⟩
/-- Rotation entry 3579 in the panel certificates modulo 241. -/
noncomputable def e241x3579 : Entry :=
  ⟨((3600,300,135),(300,-2385,-2700),(-135,2700,-2400)),0,0,207⟩
/-- Rotation entry 3580 in the panel certificates modulo 241. -/
noncomputable def e241x3580 : Entry := ⟨((2400,-135,-2700),(135,-3600,300),(2700,300,2385)),0,0,209⟩
/-- Rotation entry 3581 in the panel certificates modulo 241. -/
noncomputable def e241x3581 : Entry :=
  ⟨((2880,1785,-1260),(1260,-3060,-1455),(1785,-720,3060)),0,0,225⟩
/-- Rotation entry 3582 in the panel certificates modulo 241. -/
noncomputable def e241x3582 : Entry :=
  ⟨((-2170,1285,-2590),(-2510,770,2485),(-1435,-3290,-430)),3,0,20⟩
/-- Rotation entry 3583 in the panel certificates modulo 241. -/
noncomputable def e241x3583 : Entry :=
  ⟨((-3110,1730,-635),(-965,-2590,-2330),(1570,1835,-2690)),3,0,23⟩
/-- Rotation entry 3584 in the panel certificates modulo 241. -/
noncomputable def e241x3584 : Entry :=
  ⟨((-2290,2170,-1765),(-1570,-2885,-1510),(2315,190,-2770)),3,0,62⟩
/-- Rotation entry 3585 in the panel certificates modulo 241. -/
noncomputable def e241x3585 : Entry :=
  ⟨((3355,-1210,-590),(1010,3310,-1045),(-890,-805,-3410)),3,0,67⟩
/-- Rotation entry 3586 in the panel certificates modulo 241. -/
noncomputable def e241x3586 : Entry := ⟨((1090,2645,-2210),(3445,-910,610),(110,2290,2795)),3,0,94⟩
/-- Rotation entry 3587 in the panel certificates modulo 241. -/
noncomputable def e241x3587 : Entry :=
  ⟨((-635,-1930,-2990),(-3470,1010,85),(790,2885,-2030)),3,0,99⟩
/-- Rotation entry 3588 in the panel certificates modulo 241. -/
noncomputable def e241x3588 : Entry :=
  ⟨((-2315,-1510,-2330),(-890,-2470,2485),(2630,-2165,-1210)),3,0,101⟩
/-- Rotation entry 3589 in the panel certificates modulo 241. -/
noncomputable def e241x3589 : Entry :=
  ⟨((-1490,-2830,-1685),(-3115,610,1730),(-1070,2165,-2690)),3,0,106⟩
/-- Rotation entry 3590 in the panel certificates modulo 241. -/
noncomputable def e241x3590 : Entry :=
  ⟨((-610,-1730,-3115),(2165,-2690,1070),(-2830,-1685,1490)),3,0,135⟩
/-- Rotation entry 3591 in the panel certificates modulo 241. -/
noncomputable def e241x3591 : Entry :=
  ⟨((590,1210,-3355),(1045,-3310,-1010),(-3410,-805,-890)),3,0,144⟩
/-- Rotation entry 3592 in the panel certificates modulo 241. -/
noncomputable def e241x3592 : Entry :=
  ⟨((3310,-1045,-1010),(805,3410,-890),(-1210,-590,-3355)),3,0,155⟩
/-- Rotation entry 3593 in the panel certificates modulo 241. -/
noncomputable def e241x3593 : Entry := ⟨((1195,3410,-110),(-110,155,3610),(3410,-1190,155)),3,0,156⟩
/-- Rotation entry 3594 in the panel certificates modulo 241. -/
noncomputable def e241x3594 : Entry := ⟨((1930,2990,-635),(1010,85,3470),(2885,-2030,-790)),3,0,160⟩
/-- Rotation entry 3595 in the panel certificates modulo 241. -/
noncomputable def e241x3595 : Entry :=
  ⟨((-2885,350,-2150),(1150,3275,-1010),(1850,-1490,-2725)),3,0,163⟩
/-- Rotation entry 3596 in the panel certificates modulo 241. -/
noncomputable def e241x3596 : Entry :=
  ⟨((-350,2150,-2885),(-1490,-2725,-1850),(-3275,1010,1150)),3,0,176⟩
/-- Rotation entry 3597 in the panel certificates modulo 241. -/
noncomputable def e241x3597 : Entry :=
  ⟨((-1090,-110,-3445),(2210,-2795,-610),(2645,2290,-910)),3,0,192⟩
/-- Rotation entry 3598 in the panel certificates modulo 241. -/
noncomputable def e241x3598 : Entry := ⟨((3430,965,610),(-715,310,3530),(-890,3470,-485)),3,0,211⟩
/-- Rotation entry 3599 in the panel certificates modulo 241. -/
noncomputable def e241x3599 : Entry :=
  ⟨((-310,-2690,-2395),(-1310,-2155,2590),(3355,-1090,790)),3,0,219⟩
/-- Rotation entry 3600 in the panel certificates modulo 241. -/
noncomputable def e241x3600 : Entry :=
  ⟨((2330,2485,-1210),(-1510,2470,2165),(2315,-890,2630)),3,0,241⟩
/-- Rotation entry 3601 in the panel certificates modulo 241. -/
noncomputable def e241x3601 : Entry :=
  ⟨((2520,2535,-540),(-1056,1692,3015),(2367,-1944,1920)),0,1,12⟩
/-- Rotation entry 3602 in the panel certificates modulo 241. -/
noncomputable def e241x3602 : Entry :=
  ⟨((1455,2340,-2340),(-3276,657,-1380),(468,-2676,-2385)),0,1,14⟩
/-- Rotation entry 3603 in the panel certificates modulo 241. -/
noncomputable def e241x3603 : Entry :=
  ⟨((2169,2892,0),(2508,-1881,-1800),(-1440,1080,-3135)),0,1,24⟩
/-- Rotation entry 3604 in the panel certificates modulo 241. -/
noncomputable def e241x3604 : Entry :=
  ⟨((-2535,2520,-540),(-1944,-2367,-1920),(1692,1056,-3015)),0,1,34⟩
/-- Rotation entry 3605 in the panel certificates modulo 241. -/
noncomputable def e241x3605 : Entry := ⟨((3345,-540,-1260),(1188,-516,3375),(684,3537,300)),0,1,59⟩
/-- Rotation entry 3606 in the panel certificates modulo 241. -/
noncomputable def e241x3606 : Entry :=
  ⟨((2961,-2052,-300),(-1380,-2340,2385),(-1548,-1839,-2700)),0,1,118⟩
/-- Rotation entry 3607 in the panel certificates modulo 241. -/
noncomputable def e241x3607 : Entry := ⟨((-273,-3564,-540),(3564,-348,495),(540,495,-3540)),0,1,122⟩
/-- Rotation entry 3608 in the panel certificates modulo 241. -/
noncomputable def e241x3608 : Entry :=
  ⟨((3375,-300,1260),(-828,-3204,1455),(996,-1647,-3060)),0,1,128⟩
/-- Rotation entry 3609 in the panel certificates modulo 241. -/
noncomputable def e241x3609 : Entry := ⟨((3600,300,-135),(288,-3591,-300),(-159,288,-3600)),0,1,189⟩
/-- Rotation entry 3610 in the panel certificates modulo 241. -/
noncomputable def e241x3610 : Entry :=
  ⟨((36,-2352,-2745),(-3600,225,-240),(-327,-2736,2340)),0,1,242⟩
/-- Rotation entry 3611 in the panel certificates modulo 241. -/
noncomputable def e241x3611 : Entry := ⟨((0,3615,0),(3135,0,1800),(1800,0,-3135)),0,0,2⟩
/-- Rotation entry 3612 in the panel certificates modulo 241. -/
noncomputable def e241x3612 : Entry :=
  ⟨((1080,2340,-2535),(2340,1455,2340),(2535,-2340,-1080)),0,0,35⟩
/-- Rotation entry 3613 in the panel certificates modulo 241. -/
noncomputable def e241x3613 : Entry :=
  ⟨((1860,-2385,-1980),(-2745,-2340,240),(-1440,1380,-3015)),0,0,110⟩
/-- Rotation entry 3614 in the panel certificates modulo 241. -/
noncomputable def e241x3614 : Entry :=
  ⟨((3015,240,-1980),(-1380,-2340,-2385),(-1440,2745,-1860)),0,0,144⟩
/-- Rotation entry 3615 in the panel certificates modulo 241. -/
noncomputable def e241x3615 : Entry :=
  ⟨((2690,-155,-2410),(890,-3290,1205),(-2245,-1490,-2410)),3,0,4⟩
/-- Rotation entry 3616 in the panel certificates modulo 241. -/
noncomputable def e241x3616 : Entry :=
  ⟨((1370,-1685,-2890),(-485,-3190,1630),(-3310,-230,-1435)),3,0,13⟩
/-- Rotation entry 3617 in the panel certificates modulo 241. -/
noncomputable def e241x3617 : Entry :=
  ⟨((2510,-245,-2590),(2555,910,2390),(-490,3490,-805)),3,0,166⟩
/-- Rotation entry 3618 in the panel certificates modulo 241. -/
noncomputable def e241x3618 : Entry :=
  ⟨((1925,550,-3010),(-2510,-1750,-1925),(1750,-3115,550)),3,0,171⟩
/-- Rotation entry 3619 in the panel certificates modulo 241. -/
noncomputable def e241x3619 : Entry :=
  ⟨((110,3445,-1090),(-2290,910,2645),(-2795,-610,-2210)),3,0,195⟩
/-- Rotation entry 3620 in the panel certificates modulo 241. -/
noncomputable def e241x3620 : Entry :=
  ⟨((-1730,2690,-1685),(-610,-2165,-2830),(3115,1070,-1490)),3,0,217⟩
/-- Rotation entry 3621 in the panel certificates modulo 241. -/
noncomputable def e241x3621 : Entry :=
  ⟨((1190,2170,-2635),(-2635,-1190,-2170),(-2170,2635,1190)),3,0,240⟩
/-- Rotation entry 3622 in the panel certificates modulo 241. -/
noncomputable def e241x3622 : Entry :=
  ⟨((828,3204,-1455),(3375,-300,1260),(-996,1647,3060)),0,1,128⟩
/-- Rotation entry 3623 in the panel certificates modulo 241. -/
noncomputable def e241x3623 : Entry :=
  ⟨((-240,-2745,-2340),(3393,624,-1080),(-1224,2268,-2535)),0,1,143⟩
/-- Rotation entry 3624 in the panel certificates modulo 241. -/
noncomputable def e241x3624 : Entry :=
  ⟨((-1881,-408,-3060),(-408,-3519,720),(-3060,720,1785)),0,1,211⟩
/-- Rotation entry 3625 in the panel certificates modulo 241. -/
noncomputable def e241x3625 : Entry := ⟨((-266,2162,-2885),(-3605,-190,190),(-38,2891,2170)),3,1,15⟩
/-- Rotation entry 3626 in the panel certificates modulo 241. -/
noncomputable def e241x3626 : Entry := ⟨((-85,2890,-2170),(-3610,-170,-85),(-170,2165,2890)),3,0,5⟩
/-- Rotation entry 3627 in the panel certificates modulo 241. -/
noncomputable def e241x3627 : Entry :=
  ⟨((-3190,1195,-1210),(-1595,-1210,3010),(-590,-3190,-1595)),3,0,12⟩
/-- Rotation entry 3628 in the panel certificates modulo 241. -/
noncomputable def e241x3628 : Entry := ⟨((2165,-170,-2890),(170,3610,-85),(-2890,85,-2170)),3,0,34⟩
/-- Rotation entry 3629 in the panel certificates modulo 241. -/
noncomputable def e241x3629 : Entry :=
  ⟨((3125,490,-1750),(-490,-3125,-1750),(-1750,1750,-2635)),3,0,44⟩
/-- Rotation entry 3630 in the panel certificates modulo 241. -/
noncomputable def e241x3630 : Entry :=
  ⟨((-1835,-2590,-1730),(-1570,-965,3110),(-2690,2330,-635)),3,0,89⟩
/-- Rotation entry 3631 in the panel certificates modulo 241. -/
noncomputable def e241x3631 : Entry :=
  ⟨((2510,1435,-2170),(770,-3290,-1285),(2485,-430,2590)),3,0,150⟩
/-- Rotation entry 3632 in the panel certificates modulo 241. -/
noncomputable def e241x3632 : Entry :=
  ⟨((3470,-965,-310),(-890,-3430,715),(-485,-610,-3530)),3,0,154⟩
/-- Rotation entry 3633 in the panel certificates modulo 241. -/
noncomputable def e241x3633 : Entry :=
  ⟨((2770,-715,-2210),(-2210,-1870,-2165),(-715,3010,-1870)),3,0,173⟩
/-- Rotation entry 3634 in the panel certificates modulo 241. -/
noncomputable def e241x3634 : Entry :=
  ⟨((1150,-1675,-2990),(-3365,-1150,-650),(650,-2990,1925)),3,0,212⟩
/-- Rotation entry 3635 in the panel certificates modulo 241. -/
noncomputable def e241x3635 : Entry :=
  ⟨((2395,-310,-2690),(2590,1310,2155),(790,-3355,1090)),3,0,213⟩
/-- Rotation entry 3636 in the panel certificates modulo 241. -/
noncomputable def e241x3636 : Entry :=
  ⟨((-3355,790,-1090),(1310,2590,-2155),(310,-2395,-2690)),3,0,224⟩
/-- Rotation entry 3637 in the panel certificates modulo 241. -/
noncomputable def e241x3637 : Entry :=
  ⟨((-2635,-1190,-2170),(-2170,2635,1190),(-1190,-2170,2635)),3,0,240⟩
/-- Rotation entry 3638 in the panel certificates modulo 241. -/
noncomputable def e241x3638 : Entry := ⟨((-1080,1881,-2892),(-1440,2508,2169),(3135,1800,0)),0,5,1⟩
/-- Rotation entry 3639 in the panel certificates modulo 241. -/
noncomputable def e241x3639 : Entry :=
  ⟨((2340,-2535,-1080),(2745,2268,624),(-240,1224,-3393)),0,5,14⟩
/-- Rotation entry 3640 in the panel certificates modulo 241. -/
noncomputable def e241x3640 : Entry :=
  ⟨((-2340,-2535,-1080),(-2745,2268,624),(240,1224,-3393)),0,5,15⟩
/-- Rotation entry 3641 in the panel certificates modulo 241. -/
noncomputable def e241x3641 : Entry :=
  ⟨((-1380,-3303,-504),(3015,-996,-1728),(-1440,1080,-3135)),0,5,24⟩
/-- Rotation entry 3642 in the panel certificates modulo 241. -/
noncomputable def e241x3642 : Entry :=
  ⟨((-3015,-1692,-1056),(1920,-1944,-2367),(-540,2535,-2520)),0,5,59⟩
/-- Rotation entry 3643 in the panel certificates modulo 241. -/
noncomputable def e241x3643 : Entry := ⟨((-3615,0,0),(0,-3321,-1428),(0,1428,-3321)),0,5,66⟩
/-- Rotation entry 3644 in the panel certificates modulo 241. -/
noncomputable def e241x3644 : Entry :=
  ⟨((-1260,300,-3375),(-3345,-684,1188),(540,-3537,-516)),0,5,102⟩
/-- Rotation entry 3645 in the panel certificates modulo 241. -/
noncomputable def e241x3645 : Entry :=
  ⟨((540,495,-3540),(-1260,-3324,-657),(3345,-1332,324)),0,5,122⟩
/-- Rotation entry 3646 in the panel certificates modulo 241. -/
noncomputable def e241x3646 : Entry :=
  ⟨((1260,1575,-3000),(-2880,2184,-63),(1785,2412,2016)),0,5,128⟩
/-- Rotation entry 3647 in the panel certificates modulo 241. -/
noncomputable def e241x3647 : Entry :=
  ⟨((2535,1692,-1944),(2520,-1056,2367),(-540,3015,1920)),0,5,167⟩
/-- Rotation entry 3648 in the panel certificates modulo 241. -/
noncomputable def e241x3648 : Entry :=
  ⟨((-1260,1233,-3156),(3060,1860,-495),(-1455,2844,1692)),0,5,176⟩
/-- Rotation entry 3649 in the panel certificates modulo 241. -/
noncomputable def e241x3649 : Entry :=
  ⟨((135,-2700,-2400),(-1920,-2088,2241),(-3060,1191,-1512)),0,5,189⟩
/-- Rotation entry 3650 in the panel certificates modulo 241. -/
noncomputable def e241x3650 : Entry :=
  ⟨((3060,-720,-1785),(135,-3264,1548),(-1920,-1377,-2736)),0,5,211⟩
/-- Rotation entry 3651 in the panel certificates modulo 241. -/
noncomputable def e241x3651 : Entry :=
  ⟨((1860,-1233,-2844),(495,-3156,1692),(3060,1260,1455)),0,5,217⟩
/-- Rotation entry 3652 in the panel certificates modulo 241. -/
noncomputable def e241x3652 : Entry :=
  ⟨((2410,-1205,-2410),(1205,3374,-482),(-2410,482,-2651)),2,6,0⟩
/-- Rotation entry 3653 in the panel certificates modulo 241. -/
noncomputable def e241x3653 : Entry :=
  ⟨((-2410,-1205,-2410),(-1205,3374,-482),(2410,482,-2651)),3,6,0⟩
/-- Rotation entry 3654 in the panel certificates modulo 241. -/
noncomputable def e241x3654 : Entry :=
  ⟨((-2690,-155,-2410),(-890,-3290,1205),(2245,-1490,-2410)),2,0,1⟩
/-- Rotation entry 3655 in the panel certificates modulo 241. -/
noncomputable def e241x3655 : Entry :=
  ⟨((3190,1195,-1210),(1595,-1210,3010),(590,-3190,-1595)),2,0,5⟩
/-- Rotation entry 3656 in the panel certificates modulo 241. -/
noncomputable def e241x3656 : Entry := ⟨((85,2890,-2170),(3610,-170,-85),(170,2165,2890)),2,0,12⟩
/-- Rotation entry 3657 in the panel certificates modulo 241. -/
noncomputable def e241x3657 : Entry :=
  ⟨((-3125,490,-1750),(490,-3125,-1750),(1750,1750,-2635)),2,0,37⟩
/-- Rotation entry 3658 in the panel certificates modulo 241. -/
noncomputable def e241x3658 : Entry := ⟨((-2165,-170,-2890),(-170,3610,-85),(2890,85,-2170)),2,0,47⟩
/-- Rotation entry 3659 in the panel certificates modulo 241. -/
noncomputable def e241x3659 : Entry :=
  ⟨((2290,2170,-1765),(1570,-2885,-1510),(-2315,190,-2770)),2,0,59⟩
/-- Rotation entry 3660 in the panel certificates modulo 241. -/
noncomputable def e241x3660 : Entry :=
  ⟨((1835,-2590,-1730),(1570,-965,3110),(2690,2330,-635)),2,0,84⟩
/-- Rotation entry 3661 in the panel certificates modulo 241. -/
noncomputable def e241x3661 : Entry :=
  ⟨((635,-1930,-2990),(3470,1010,85),(-790,2885,-2030)),2,0,102⟩
/-- Rotation entry 3662 in the panel certificates modulo 241. -/
noncomputable def e241x3662 : Entry :=
  ⟨((-2510,1435,-2170),(-770,-3290,-1285),(-2485,-430,2590)),2,0,135⟩
/-- Rotation entry 3663 in the panel certificates modulo 241. -/
noncomputable def e241x3663 : Entry :=
  ⟨((610,-1730,-3115),(-2165,-2690,1070),(2830,-1685,1490)),2,0,150⟩
/-- Rotation entry 3664 in the panel certificates modulo 241. -/
noncomputable def e241x3664 : Entry :=
  ⟨((-3310,-1045,-1010),(-805,3410,-890),(1210,-590,-3355)),2,0,154⟩
/-- Rotation entry 3665 in the panel certificates modulo 241. -/
noncomputable def e241x3665 : Entry :=
  ⟨((-3470,-965,-310),(890,-3430,715),(485,-610,-3530)),2,0,155⟩
/-- Rotation entry 3666 in the panel certificates modulo 241. -/
noncomputable def e241x3666 : Entry :=
  ⟨((-2510,-245,-2590),(-2555,910,2390),(490,3490,-805)),2,0,167⟩
/-- Rotation entry 3667 in the panel certificates modulo 241. -/
noncomputable def e241x3667 : Entry :=
  ⟨((2885,350,-2150),(-1150,3275,-1010),(-1850,-1490,-2725)),2,0,170⟩
/-- Rotation entry 3668 in the panel certificates modulo 241. -/
noncomputable def e241x3668 : Entry :=
  ⟨((-2770,-715,-2210),(2210,-1870,-2165),(715,3010,-1870)),2,0,176⟩
/-- Rotation entry 3669 in the panel certificates modulo 241. -/
noncomputable def e241x3669 : Entry :=
  ⟨((1090,-110,-3445),(-2210,-2795,-610),(-2645,2290,-910)),2,0,189⟩
/-- Rotation entry 3670 in the panel certificates modulo 241. -/
noncomputable def e241x3670 : Entry :=
  ⟨((-2395,-310,-2690),(-2590,1310,2155),(-790,-3355,1090)),2,0,212⟩
/-- Rotation entry 3671 in the panel certificates modulo 241. -/
noncomputable def e241x3671 : Entry :=
  ⟨((-1150,-1675,-2990),(3365,-1150,-650),(-650,-2990,1925)),2,0,213⟩
/-- Rotation entry 3672 in the panel certificates modulo 241. -/
noncomputable def e241x3672 : Entry :=
  ⟨((3355,790,-1090),(-1310,2590,-2155),(-310,-2395,-2690)),2,0,229⟩
/-- Rotation entry 3673 in the panel certificates modulo 241. -/
noncomputable def e241x3673 : Entry :=
  ⟨((-2330,2485,-1210),(1510,2470,2165),(-2315,-890,2630)),2,0,240⟩
/-- Rotation entry 3674 in the panel certificates modulo 241. -/
noncomputable def e241x3674 : Entry :=
  ⟨((2635,-1190,-2170),(2170,2635,1190),(1190,-2170,2635)),2,0,241⟩
/-- Rotation entry 3675 in the panel certificates modulo 241. -/
noncomputable def e241x3675 : Entry := ⟨((1080,1881,-2892),(1440,2508,2169),(-3135,1800,0)),0,5,4⟩
/-- Rotation entry 3676 in the panel certificates modulo 241. -/
noncomputable def e241x3676 : Entry :=
  ⟨((1380,-3303,-504),(-3015,-996,-1728),(1440,1080,-3135)),0,5,17⟩
/-- Rotation entry 3677 in the panel certificates modulo 241. -/
noncomputable def e241x3677 : Entry :=
  ⟨((3015,-1692,-1056),(-1920,-1944,-2367),(540,2535,-2520)),0,5,62⟩
/-- Rotation entry 3678 in the panel certificates modulo 241. -/
noncomputable def e241x3678 : Entry :=
  ⟨((1260,300,-3375),(3345,-684,1188),(-540,-3537,-516)),0,5,99⟩
/-- Rotation entry 3679 in the panel certificates modulo 241. -/
noncomputable def e241x3679 : Entry :=
  ⟨((-540,495,-3540),(1260,-3324,-657),(-3345,-1332,324)),0,5,115⟩
/-- Rotation entry 3680 in the panel certificates modulo 241. -/
noncomputable def e241x3680 : Entry :=
  ⟨((-1260,1575,-3000),(2880,2184,-63),(-1785,2412,2016)),0,5,133⟩
/-- Rotation entry 3681 in the panel certificates modulo 241. -/
noncomputable def e241x3681 : Entry :=
  ⟨((-2535,1692,-1944),(-2520,-1056,2367),(540,3015,1920)),0,5,166⟩
/-- Rotation entry 3682 in the panel certificates modulo 241. -/
noncomputable def e241x3682 : Entry :=
  ⟨((1260,1233,-3156),(-3060,1860,-495),(1455,2844,1692)),0,5,173⟩
/-- Rotation entry 3683 in the panel certificates modulo 241. -/
noncomputable def e241x3683 : Entry :=
  ⟨((-135,-2700,-2400),(1920,-2088,2241),(3060,1191,-1512)),0,5,192⟩
/-- Rotation entry 3684 in the panel certificates modulo 241. -/
noncomputable def e241x3684 : Entry :=
  ⟨((-3060,-720,-1785),(135,3264,-1548),(1920,-1377,-2736)),0,5,214⟩
/-- Rotation entry 3685 in the panel certificates modulo 241. -/
noncomputable def e241x3685 : Entry :=
  ⟨((-1860,-1233,-2844),(-495,-3156,1692),(-3060,1260,1455)),0,5,220⟩
/-- Rotation entry 3686 in the panel certificates modulo 241. -/
noncomputable def e241x3686 : Entry :=
  ⟨((-3374,482,-1205),(-1205,-2410,2410),(-482,2651,2410)),3,4,0⟩
/-- Rotation entry 3687 in the panel certificates modulo 241. -/
noncomputable def e241x3687 : Entry :=
  ⟨((2520,1260,-2265),(-540,3345,1260),(-2535,540,-2520)),0,0,40⟩
/-- Rotation entry 3688 in the panel certificates modulo 241. -/
noncomputable def e241x3688 : Entry :=
  ⟨((-3540,720,135),(540,3015,-1920),(-495,-1860,-3060)),0,0,96⟩
/-- Rotation entry 3689 in the panel certificates modulo 241. -/
noncomputable def e241x3689 : Entry :=
  ⟨((-240,-3015,-1980),(-2340,-1380,2385),(2745,-1440,1860)),0,0,155⟩
/-- Rotation entry 3690 in the panel certificates modulo 241. -/
noncomputable def e241x3690 : Entry :=
  ⟨((-3540,720,-135),(-495,-1860,3060),(-540,-3015,-1920)),0,0,166⟩
/-- Rotation entry 3691 in the panel certificates modulo 241. -/
noncomputable def e241x3691 : Entry :=
  ⟨((-3600,300,135),(-300,-2385,-2700),(135,2700,-2400)),0,0,206⟩
/-- Rotation entry 3692 in the panel certificates modulo 241. -/
noncomputable def e241x3692 : Entry :=
  ⟨((-1370,-1685,-2890),(485,-3190,1630),(3310,-230,-1435)),2,0,16⟩
/-- Rotation entry 3693 in the panel certificates modulo 241. -/
noncomputable def e241x3693 : Entry :=
  ⟨((3110,1730,-635),(965,-2590,-2330),(-1570,1835,-2690)),2,0,18⟩
/-- Rotation entry 3694 in the panel certificates modulo 241. -/
noncomputable def e241x3694 : Entry :=
  ⟨((-1090,2645,-2210),(-3445,-910,610),(-110,2290,2795)),2,0,95⟩
/-- Rotation entry 3695 in the panel certificates modulo 241. -/
noncomputable def e241x3695 : Entry :=
  ⟨((-1195,3410,-110),(110,155,3610),(-3410,-1190,155)),2,0,153⟩
/-- Rotation entry 3696 in the panel certificates modulo 241. -/
noncomputable def e241x3696 : Entry :=
  ⟨((-1930,2990,-635),(-1010,85,3470),(-2885,-2030,-790)),2,0,161⟩
/-- Rotation entry 3697 in the panel certificates modulo 241. -/
noncomputable def e241x3697 : Entry :=
  ⟨((350,2150,-2885),(1490,-2725,-1850),(3275,1010,1150)),2,0,173⟩
/-- Rotation entry 3698 in the panel certificates modulo 241. -/
noncomputable def e241x3698 : Entry :=
  ⟨((-1925,550,-3010),(2510,-1750,-1925),(-1750,-3115,550)),2,0,178⟩
/-- Rotation entry 3699 in the panel certificates modulo 241. -/
noncomputable def e241x3699 : Entry :=
  ⟨((-110,3445,-1090),(2290,910,2645),(2795,-610,-2210)),2,0,198⟩
/-- Rotation entry 3700 in the panel certificates modulo 241. -/
noncomputable def e241x3700 : Entry :=
  ⟨((1730,2690,-1685),(610,-2165,-2830),(-3115,1070,-1490)),2,0,220⟩
/-- Rotation entry 3701 in the panel certificates modulo 241. -/
noncomputable def e241x3701 : Entry :=
  ⟨((-1190,2170,-2635),(2635,-1190,-2170),(2170,2635,1190)),2,0,241⟩
/-- Rotation entry 3702 in the panel certificates modulo 241. -/
noncomputable def e241x3702 : Entry :=
  ⟨((-2520,2535,-540),(1056,1692,3015),(-2367,-1944,1920)),0,4,5⟩
/-- Rotation entry 3703 in the panel certificates modulo 241. -/
noncomputable def e241x3703 : Entry :=
  ⟨((-1455,2340,-2340),(3276,657,-1380),(-468,-2676,-2385)),0,4,15⟩
/-- Rotation entry 3704 in the panel certificates modulo 241. -/
noncomputable def e241x3704 : Entry :=
  ⟨((-2169,2892,0),(-2508,-1881,-1800),(1440,1080,-3135)),0,4,17⟩
/-- Rotation entry 3705 in the panel certificates modulo 241. -/
noncomputable def e241x3705 : Entry :=
  ⟨((-2535,-2520,540),(1944,-2367,-1920),(-1692,1056,-3015)),0,4,47⟩
/-- Rotation entry 3706 in the panel certificates modulo 241. -/
noncomputable def e241x3706 : Entry :=
  ⟨((-3345,-540,-1260),(-1188,-516,3375),(-684,3537,300)),0,4,62⟩
/-- Rotation entry 3707 in the panel certificates modulo 241. -/
noncomputable def e241x3707 : Entry :=
  ⟨((273,-3564,-540),(-3564,-348,495),(-540,495,-3540)),0,4,115⟩
/-- Rotation entry 3708 in the panel certificates modulo 241. -/
noncomputable def e241x3708 : Entry :=
  ⟨((-828,3204,-1455),(-3375,-300,1260),(996,1647,3060)),0,4,133⟩
/-- Rotation entry 3709 in the panel certificates modulo 241. -/
noncomputable def e241x3709 : Entry :=
  ⟨((240,-2745,-2340),(-3393,624,-1080),(1224,2268,-2535)),0,4,142⟩
/-- Rotation entry 3710 in the panel certificates modulo 241. -/
noncomputable def e241x3710 : Entry :=
  ⟨((-3600,300,-135),(-288,-3591,-300),(159,288,-3600)),0,4,192⟩
/-- Rotation entry 3711 in the panel certificates modulo 241. -/
noncomputable def e241x3711 : Entry := ⟨((1881,-408,-3060),(408,-3519,720),(3060,720,1785)),0,4,214⟩
/-- Rotation entry 3712 in the panel certificates modulo 241. -/
noncomputable def e241x3712 : Entry := ⟨((266,2162,-2885),(3605,-190,190),(38,2891,2170)),2,4,14⟩
/-- Rotation entry 3713 in the panel certificates modulo 241. -/
noncomputable def e241x3713 : Entry :=
  ⟨((-2651,-482,-2410),(482,3374,-1205),(-2410,1205,2410)),2,4,0⟩
/-- Rotation entry 3714 in the panel certificates modulo 241. -/
noncomputable def e241x3714 : Entry :=
  ⟨((-2520,-540,-2535),(1260,-3345,-540),(-2265,-1260,2520)),0,0,8⟩
/-- Rotation entry 3715 in the panel certificates modulo 241. -/
noncomputable def e241x3715 : Entry :=
  ⟨((-2880,1785,-1260),(-1260,-3060,-1455),(-1785,-720,3060)),0,0,228⟩
/-- Rotation entry 3716 in the panel certificates modulo 241. -/
noncomputable def e241x3716 : Entry :=
  ⟨((2170,1285,-2590),(2510,770,2485),(1435,-3290,-430)),2,0,21⟩
/-- Rotation entry 3717 in the panel certificates modulo 241. -/
noncomputable def e241x3717 : Entry :=
  ⟨((-3355,-1210,-590),(-1010,3310,-1045),(890,-805,-3410)),2,0,74⟩
/-- Rotation entry 3718 in the panel certificates modulo 241. -/
noncomputable def e241x3718 : Entry :=
  ⟨((2315,-1510,-2330),(890,-2470,2485),(-2630,-2165,-1210)),2,0,100⟩
/-- Rotation entry 3719 in the panel certificates modulo 241. -/
noncomputable def e241x3719 : Entry :=
  ⟨((1490,-2830,-1685),(3115,610,1730),(1070,2165,-2690)),2,0,107⟩
/-- Rotation entry 3720 in the panel certificates modulo 241. -/
noncomputable def e241x3720 : Entry :=
  ⟨((-590,1210,-3355),(-1045,-3310,-1010),(3410,-805,-890)),2,0,141⟩
/-- Rotation entry 3721 in the panel certificates modulo 241. -/
noncomputable def e241x3721 : Entry := ⟨((-3430,965,610),(715,310,3530),(890,3470,-485)),2,0,214⟩
/-- Rotation entry 3722 in the panel certificates modulo 241. -/
noncomputable def e241x3722 : Entry :=
  ⟨((310,-2690,-2395),(1310,-2155,2590),(-3355,-1090,790)),2,0,218⟩
/-- Rotation entry 3723 in the panel certificates modulo 241. -/
noncomputable def e241x3723 : Entry :=
  ⟨((-2961,-2052,-300),(1380,-2340,2385),(1548,-1839,-2700)),0,4,119⟩
/-- Rotation entry 3724 in the panel certificates modulo 241. -/
noncomputable def e241x3724 : Entry :=
  ⟨((-3375,-300,1260),(828,-3204,1455),(-996,-1647,-3060)),0,4,133⟩
/-- Rotation entry 3725 in the panel certificates modulo 241. -/
noncomputable def e241x3725 : Entry :=
  ⟨((-36,-2352,-2745),(3600,225,-240),(-327,2736,-2340)),0,4,239⟩
/-- Rotation entry 3726 in the panel certificates modulo 241. -/
noncomputable def e241x3726 : Entry := ⟨((482,2410,-2651),(1205,2410,2410),(3374,-1205,-482)),4,3,0⟩
/-- Rotation entry 3727 in the panel certificates modulo 241. -/
noncomputable def e241x3727 : Entry :=
  ⟨((2340,240,-2745),(-1380,-3015,-1440),(2385,-1980,1860)),0,0,182⟩
/-- Rotation entry 3728 in the panel certificates modulo 241. -/
noncomputable def e241x3728 : Entry :=
  ⟨((-110,-2290,-2795),(1090,2645,-2210),(3445,-910,610)),3,0,94⟩
/-- Rotation entry 3729 in the panel certificates modulo 241. -/
noncomputable def e241x3729 : Entry :=
  ⟨((2330,-635,2690),(-965,3110,1570),(2590,1730,-1835)),3,0,95⟩
/-- Rotation entry 3730 in the panel certificates modulo 241. -/
noncomputable def e241x3730 : Entry :=
  ⟨((2870,1210,1835),(-1310,3365,-170),(1765,530,-3110)),3,0,127⟩
/-- Rotation entry 3731 in the panel certificates modulo 241. -/
noncomputable def e241x3731 : Entry :=
  ⟨((2770,-1765,1510),(190,-2170,-2885),(2315,2290,-1570)),3,0,158⟩
/-- Rotation entry 3732 in the panel certificates modulo 241. -/
noncomputable def e241x3732 : Entry := ⟨((2555,490,2510),(-910,3490,245),(2390,805,-2590)),3,0,206⟩
/-- Rotation entry 3733 in the panel certificates modulo 241. -/
noncomputable def e241x3733 : Entry :=
  ⟨((2395,-310,-2690),(-2590,-1310,-2155),(790,-3355,1090)),3,0,213⟩
/-- Rotation entry 3734 in the panel certificates modulo 241. -/
noncomputable def e241x3734 : Entry :=
  ⟨((-610,-965,-3430),(-3530,-310,715),(-485,3470,-890)),3,0,228⟩
/-- Rotation entry 3735 in the panel certificates modulo 241. -/
noncomputable def e241x3735 : Entry :=
  ⟨((2470,-1510,-2165),(-890,2315,-2630),(-2485,-2330,-1210)),3,0,242⟩
/-- Rotation entry 3736 in the panel certificates modulo 241. -/
noncomputable def e241x3736 : Entry := ⟨((3588,0,441),(-441,0,3588),(0,3615,0)),0,3,3⟩
/-- Rotation entry 3737 in the panel certificates modulo 241. -/
noncomputable def e241x3737 : Entry :=
  ⟨((3240,1185,1080),(-729,-1080,3372),(1428,-3240,-729)),0,3,23⟩
/-- Rotation entry 3738 in the panel certificates modulo 241. -/
noncomputable def e241x3738 : Entry :=
  ⟨((2535,540,2520),(-1692,3015,1056),(1944,1920,-2367)),0,3,42⟩
/-- Rotation entry 3739 in the panel certificates modulo 241. -/
noncomputable def e241x3739 : Entry := ⟨((3024,225,1968),(-1980,240,3015),(-57,3600,-324)),0,3,67⟩
/-- Rotation entry 3740 in the panel certificates modulo 241. -/
noncomputable def e241x3740 : Entry := ⟨((3537,540,-516),(-684,3345,-1188),(300,1260,3375)),0,3,76⟩
/-- Rotation entry 3741 in the panel certificates modulo 241. -/
noncomputable def e241x3741 : Entry :=
  ⟨((1575,-3240,-300),(-792,-705,3456),(3156,1440,1017)),0,3,82⟩
/-- Rotation entry 3742 in the panel certificates modulo 241. -/
noncomputable def e241x3742 : Entry := ⟨((321,-720,-3528),(-3600,-135,-300),(72,-3540,729)),0,3,193⟩
/-- Rotation entry 3743 in the panel certificates modulo 241. -/
noncomputable def e241x3743 : Entry :=
  ⟨((1377,1920,-2736),(-720,3060,1785),(3264,-135,1548)),0,3,216⟩
/-- Rotation entry 3744 in the panel certificates modulo 241. -/
noncomputable def e241x3744 : Entry :=
  ⟨((3156,495,1692),(-1233,-1860,2844),(-1260,3060,1455)),0,3,225⟩
/-- Rotation entry 3745 in the panel certificates modulo 241. -/
noncomputable def e241x3745 : Entry := ⟨((3060,1785,720),(408,720,-3519),(1881,-3060,-408)),0,3,231⟩
/-- Rotation entry 3746 in the panel certificates modulo 241. -/
noncomputable def e241x3746 : Entry :=
  ⟨((2745,-2352,36),(-240,-225,3600),(-2340,-2736,-327)),0,6,238⟩
/-- Rotation entry 3747 in the panel certificates modulo 241. -/
noncomputable def e241x3747 : Entry :=
  ⟨((85,2990,-2030),(-3382,-650,-1099),(1274,-1925,-2782)),3,3,122⟩
/-- Rotation entry 3748 in the panel certificates modulo 241. -/
noncomputable def e241x3748 : Entry :=
  ⟨((2340,-2745,240),(-1380,-1440,-3015),(2385,1860,-1980)),0,0,68⟩
/-- Rotation entry 3749 in the panel certificates modulo 241. -/
noncomputable def e241x3749 : Entry := ⟨((3550,250,635),(475,1510,-3250),(-490,3275,1450)),2,0,34⟩
/-- Rotation entry 3750 in the panel certificates modulo 241. -/
noncomputable def e241x3750 : Entry :=
  ⟨((2770,1510,-1765),(190,-2885,-2170),(2315,-1570,2290)),2,0,105⟩
/-- Rotation entry 3751 in the panel certificates modulo 241. -/
noncomputable def e241x3751 : Entry :=
  ⟨((2870,1835,1210),(-1310,-170,3365),(1765,-3110,530)),2,0,133⟩
/-- Rotation entry 3752 in the panel certificates modulo 241. -/
noncomputable def e241x3752 : Entry :=
  ⟨((-110,-2795,-2290),(1090,-2210,2645),(3445,610,-910)),2,0,164⟩
/-- Rotation entry 3753 in the panel certificates modulo 241. -/
noncomputable def e241x3753 : Entry :=
  ⟨((2590,-1835,1730),(2330,2690,-635),(965,-1570,-3110)),2,0,169⟩
/-- Rotation entry 3754 in the panel certificates modulo 241. -/
noncomputable def e241x3754 : Entry := ⟨((2555,2510,490),(-910,245,3490),(2390,-2590,805)),2,0,188⟩
/-- Rotation entry 3755 in the panel certificates modulo 241. -/
noncomputable def e241x3755 : Entry :=
  ⟨((-610,-3430,-965),(-3530,715,-310),(-485,-890,3470)),2,0,215⟩
/-- Rotation entry 3756 in the panel certificates modulo 241. -/
noncomputable def e241x3756 : Entry :=
  ⟨((2395,-2690,-310),(-2590,-2155,-1310),(790,1090,-3355)),2,0,233⟩
/-- Rotation entry 3757 in the panel certificates modulo 241. -/
noncomputable def e241x3757 : Entry :=
  ⟨((2470,-2165,-1510),(-890,-2630,2315),(-2485,-1210,-2330)),2,0,235⟩
/-- Rotation entry 3758 in the panel certificates modulo 241. -/
noncomputable def e241x3758 : Entry :=
  ⟨((1428,-729,-3240),(-3240,-1080,-1185),(-729,3372,-1080)),0,4,20⟩
/-- Rotation entry 3759 in the panel certificates modulo 241. -/
noncomputable def e241x3759 : Entry :=
  ⟨((2535,2520,540),(-1692,1056,3015),(1944,-2367,1920)),0,4,48⟩
/-- Rotation entry 3760 in the panel certificates modulo 241. -/
noncomputable def e241x3760 : Entry :=
  ⟨((1575,-300,-3240),(-792,3456,-705),(3156,1017,1440)),0,4,101⟩
/-- Rotation entry 3761 in the panel certificates modulo 241. -/
noncomputable def e241x3761 : Entry := ⟨((3537,-516,540),(-684,-1188,3345),(300,3375,1260)),0,4,161⟩
/-- Rotation entry 3762 in the panel certificates modulo 241. -/
noncomputable def e241x3762 : Entry :=
  ⟨((1980,-3015,-240),(57,324,-3600),(-3024,-1968,-225)),0,4,184⟩
/-- Rotation entry 3763 in the panel certificates modulo 241. -/
noncomputable def e241x3763 : Entry := ⟨((321,-3528,-720),(-3600,-300,-135),(72,729,-3540)),0,4,207⟩
/-- Rotation entry 3764 in the panel certificates modulo 241. -/
noncomputable def e241x3764 : Entry := ⟨((3060,720,1785),(408,-3519,720),(1881,-408,-3060)),0,4,214⟩
/-- Rotation entry 3765 in the panel certificates modulo 241. -/
noncomputable def e241x3765 : Entry :=
  ⟨((3156,1692,495),(-1233,2844,-1860),(-1260,1455,3060)),0,4,222⟩
/-- Rotation entry 3766 in the panel certificates modulo 241. -/
noncomputable def e241x3766 : Entry :=
  ⟨((1377,-2736,1920),(-720,1785,3060),(3264,1548,-135)),0,4,226⟩
/-- Rotation entry 3767 in the panel certificates modulo 241. -/
noncomputable def e241x3767 : Entry :=
  ⟨((2745,36,-2352),(-240,3600,-225),(-2340,-327,-2736)),0,5,239⟩
/-- Rotation entry 3768 in the panel certificates modulo 241. -/
noncomputable def e241x3768 : Entry :=
  ⟨((85,-2030,2990),(-3382,-1099,-650),(1274,-2782,-1925)),2,4,137⟩
/-- Rotation entry 3769 in the panel certificates modulo 241. -/
noncomputable def e241x3769 : Entry :=
  ⟨((-482,-2651,2410),(-1205,2410,2410),(-3374,-482,-1205)),1,1,0⟩
/-- Rotation entry 3770 in the panel certificates modulo 241. -/
noncomputable def e241x3770 : Entry :=
  ⟨((-2340,240,-2745),(1380,-3015,-1440),(-2385,-1980,1860)),0,0,183⟩
/-- Rotation entry 3771 in the panel certificates modulo 241. -/
noncomputable def e241x3771 : Entry :=
  ⟨((-2330,-635,2690),(965,3110,1570),(-2590,1730,-1835)),2,0,94⟩
/-- Rotation entry 3772 in the panel certificates modulo 241. -/
noncomputable def e241x3772 : Entry :=
  ⟨((110,-2290,-2795),(-1090,2645,-2210),(-3445,-910,610)),2,0,95⟩
/-- Rotation entry 3773 in the panel certificates modulo 241. -/
noncomputable def e241x3773 : Entry :=
  ⟨((-2870,1210,1835),(1310,3365,-170),(-1765,530,-3110)),2,0,134⟩
/-- Rotation entry 3774 in the panel certificates modulo 241. -/
noncomputable def e241x3774 : Entry :=
  ⟨((-2770,-1765,1510),(-190,-2170,-2885),(-2315,2290,-1570)),2,0,151⟩
/-- Rotation entry 3775 in the panel certificates modulo 241. -/
noncomputable def e241x3775 : Entry := ⟨((-2555,490,2510),(910,3490,245),(-2390,805,-2590)),2,0,207⟩
/-- Rotation entry 3776 in the panel certificates modulo 241. -/
noncomputable def e241x3776 : Entry :=
  ⟨((-2395,-310,-2690),(2590,-1310,-2155),(-790,-3355,1090)),2,0,212⟩
/-- Rotation entry 3777 in the panel certificates modulo 241. -/
noncomputable def e241x3777 : Entry := ⟨((610,-965,-3430),(3530,-310,715),(485,3470,-890)),2,0,225⟩
/-- Rotation entry 3778 in the panel certificates modulo 241. -/
noncomputable def e241x3778 : Entry :=
  ⟨((-2470,-1510,-2165),(890,2315,-2630),(2485,-2330,-1210)),2,0,239⟩
/-- Rotation entry 3779 in the panel certificates modulo 241. -/
noncomputable def e241x3779 : Entry := ⟨((-3588,0,441),(441,0,3588),(0,3615,0)),0,2,2⟩
/-- Rotation entry 3780 in the panel certificates modulo 241. -/
noncomputable def e241x3780 : Entry :=
  ⟨((-3240,1185,1080),(729,-1080,3372),(-1428,-3240,-729)),0,2,18⟩
/-- Rotation entry 3781 in the panel certificates modulo 241. -/
noncomputable def e241x3781 : Entry :=
  ⟨((-2535,540,2520),(1692,3015,1056),(-1944,1920,-2367)),0,2,39⟩
/-- Rotation entry 3782 in the panel certificates modulo 241. -/
noncomputable def e241x3782 : Entry := ⟨((-3024,225,1968),(1980,240,3015),(57,3600,-324)),0,2,74⟩
/-- Rotation entry 3783 in the panel certificates modulo 241. -/
noncomputable def e241x3783 : Entry :=
  ⟨((-1575,-3240,-300),(792,-705,3456),(-3156,1440,1017)),0,2,75⟩
/-- Rotation entry 3784 in the panel certificates modulo 241. -/
noncomputable def e241x3784 : Entry := ⟨((-3537,540,-516),(684,3345,-1188),(-300,1260,3375)),0,2,81⟩
/-- Rotation entry 3785 in the panel certificates modulo 241. -/
noncomputable def e241x3785 : Entry :=
  ⟨((-321,-720,-3528),(3600,-135,-300),(-72,-3540,729)),0,2,188⟩
/-- Rotation entry 3786 in the panel certificates modulo 241. -/
noncomputable def e241x3786 : Entry :=
  ⟨((-1377,1920,-2736),(720,3060,1785),(-3264,-135,1548)),0,2,221⟩
/-- Rotation entry 3787 in the panel certificates modulo 241. -/
noncomputable def e241x3787 : Entry :=
  ⟨((-3156,495,1692),(1233,-1860,2844),(1260,3060,1455)),0,2,228⟩
/-- Rotation entry 3788 in the panel certificates modulo 241. -/
noncomputable def e241x3788 : Entry :=
  ⟨((-3060,1785,720),(-408,720,-3519),(-1881,-3060,-408)),0,2,234⟩
/-- Rotation entry 3789 in the panel certificates modulo 241. -/
noncomputable def e241x3789 : Entry :=
  ⟨((-2745,-2352,36),(240,-225,3600),(2340,-2736,-327)),0,6,235⟩
/-- Rotation entry 3790 in the panel certificates modulo 241. -/
noncomputable def e241x3790 : Entry :=
  ⟨((-85,2990,-2030),(3382,-650,-1099),(-1274,-1925,-2782)),2,2,115⟩
/-- Rotation entry 3791 in the panel certificates modulo 241. -/
noncomputable def e241x3791 : Entry :=
  ⟨((-2340,-2745,240),(1380,-1440,-3015),(-2385,1860,-1980)),0,0,73⟩
/-- Rotation entry 3792 in the panel certificates modulo 241. -/
noncomputable def e241x3792 : Entry := ⟨((-3550,250,635),(-475,1510,-3250),(490,3275,1450)),3,0,47⟩
/-- Rotation entry 3793 in the panel certificates modulo 241. -/
noncomputable def e241x3793 : Entry :=
  ⟨((-2770,1510,-1765),(-190,-2885,-2170),(-2315,-1570,2290)),3,0,108⟩
/-- Rotation entry 3794 in the panel certificates modulo 241. -/
noncomputable def e241x3794 : Entry :=
  ⟨((-2870,1835,1210),(1310,-170,3365),(-1765,-3110,530)),3,0,128⟩
/-- Rotation entry 3795 in the panel certificates modulo 241. -/
noncomputable def e241x3795 : Entry :=
  ⟨((-2590,-1835,1730),(-2330,2690,-635),(-965,-1570,-3110)),3,0,164⟩
/-- Rotation entry 3796 in the panel certificates modulo 241. -/
noncomputable def e241x3796 : Entry :=
  ⟨((110,-2795,-2290),(-1090,-2210,2645),(-3445,610,-910)),3,0,169⟩
/-- Rotation entry 3797 in the panel certificates modulo 241. -/
noncomputable def e241x3797 : Entry := ⟨((-2555,2510,490),(910,245,3490),(-2390,-2590,805)),3,0,193⟩
/-- Rotation entry 3798 in the panel certificates modulo 241. -/
noncomputable def e241x3798 : Entry := ⟨((610,-3430,-965),(3530,715,-310),(485,-890,3470)),3,0,222⟩
/-- Rotation entry 3799 in the panel certificates modulo 241. -/
noncomputable def e241x3799 : Entry :=
  ⟨((-2395,-2690,-310),(2590,-2155,-1310),(-790,1090,-3355)),3,0,232⟩
/-- Rotation entry 3800 in the panel certificates modulo 241. -/
noncomputable def e241x3800 : Entry :=
  ⟨((-2470,-2165,-1510),(890,-2630,2315),(2485,-1210,-2330)),3,0,238⟩
/-- Rotation entry 3801 in the panel certificates modulo 241. -/
noncomputable def e241x3801 : Entry :=
  ⟨((-1428,-729,-3240),(3240,-1080,-1185),(729,3372,-1080)),0,1,21⟩
/-- Rotation entry 3802 in the panel certificates modulo 241. -/
noncomputable def e241x3802 : Entry :=
  ⟨((-2535,2520,540),(1692,1056,3015),(-1944,-2367,1920)),0,1,33⟩
/-- Rotation entry 3803 in the panel certificates modulo 241. -/
noncomputable def e241x3803 : Entry :=
  ⟨((-1575,-300,-3240),(792,3456,-705),(-3156,1017,1440)),0,1,100⟩
/-- Rotation entry 3804 in the panel certificates modulo 241. -/
noncomputable def e241x3804 : Entry :=
  ⟨((-3537,-516,540),(684,-1188,3345),(-300,3375,1260)),0,1,160⟩
/-- Rotation entry 3805 in the panel certificates modulo 241. -/
noncomputable def e241x3805 : Entry :=
  ⟨((-1980,-3015,-240),(-57,324,-3600),(3024,-1968,-225)),0,1,181⟩
/-- Rotation entry 3806 in the panel certificates modulo 241. -/
noncomputable def e241x3806 : Entry :=
  ⟨((-321,-3528,-720),(3600,-300,-135),(-72,729,-3540)),0,1,206⟩
/-- Rotation entry 3807 in the panel certificates modulo 241. -/
noncomputable def e241x3807 : Entry :=
  ⟨((-3060,720,1785),(-408,-3519,720),(-1881,-408,-3060)),0,1,211⟩
/-- Rotation entry 3808 in the panel certificates modulo 241. -/
noncomputable def e241x3808 : Entry :=
  ⟨((-3156,1692,495),(1233,2844,-1860),(1260,1455,3060)),0,1,215⟩
/-- Rotation entry 3809 in the panel certificates modulo 241. -/
noncomputable def e241x3809 : Entry :=
  ⟨((-1377,-2736,1920),(720,1785,3060),(-3264,1548,-135)),0,1,227⟩
/-- Rotation entry 3810 in the panel certificates modulo 241. -/
noncomputable def e241x3810 : Entry :=
  ⟨((-2745,36,-2352),(240,3600,-225),(2340,-327,-2736)),0,5,242⟩
/-- Rotation entry 3811 in the panel certificates modulo 241. -/
noncomputable def e241x3811 : Entry :=
  ⟨((-85,-2030,2990),(3382,-1099,-650),(-1274,-2782,-1925)),3,1,148⟩
/-- Rotation entry 3812 in the panel certificates modulo 241. -/
noncomputable def e241x3812 : Entry :=
  ⟨((1440,1080,3135),(3240,-1185,-1080),(-705,-3240,1440)),0,0,18⟩
/-- Rotation entry 3813 in the panel certificates modulo 241. -/
noncomputable def e241x3813 : Entry := ⟨((540,2520,-2535),(-3345,1260,540),(1260,2265,2520)),0,0,57⟩
/-- Rotation entry 3814 in the panel certificates modulo 241. -/
noncomputable def e241x3814 : Entry := ⟨((-1920,3060,135),(-540,-495,3540),(3015,1860,720)),0,0,122⟩
/-- Rotation entry 3815 in the panel certificates modulo 241. -/
noncomputable def e241x3815 : Entry := ⟨((3610,-5,190),(-190,-190,3605),(-5,3610,190)),1,0,37⟩
/-- Rotation entry 3816 in the panel certificates modulo 241. -/
noncomputable def e241x3816 : Entry := ⟨((2890,2170,85),(-2165,2890,-170),(-170,85,3610)),1,0,42⟩
/-- Rotation entry 3817 in the panel certificates modulo 241. -/
noncomputable def e241x3817 : Entry := ⟨((2890,85,2170),(-2165,-170,2890),(-170,3610,85)),1,0,48⟩
/-- Rotation entry 3818 in the panel certificates modulo 241. -/
noncomputable def e241x3818 : Entry :=
  ⟨((635,3110,1730),(2330,965,-2590),(-2690,1570,-1835)),1,0,49⟩
/-- Rotation entry 3819 in the panel certificates modulo 241. -/
noncomputable def e241x3819 : Entry :=
  ⟨((635,1730,3110),(2330,-2590,965),(-2690,-1835,1570)),1,0,51⟩
/-- Rotation entry 3820 in the panel certificates modulo 241. -/
noncomputable def e241x3820 : Entry := ⟨((3250,475,1510),(1450,490,-3275),(635,-3550,-250)),1,0,59⟩
/-- Rotation entry 3821 in the panel certificates modulo 241. -/
noncomputable def e241x3821 : Entry :=
  ⟨((2330,2690,635),(-965,1570,-3110),(-2590,1835,1730)),1,0,91⟩
/-- Rotation entry 3822 in the panel certificates modulo 241. -/
noncomputable def e241x3822 : Entry :=
  ⟨((3310,1045,-1010),(805,-3410,-890),(1210,-590,3355)),1,0,108⟩
/-- Rotation entry 3823 in the panel certificates modulo 241. -/
noncomputable def e241x3823 : Entry :=
  ⟨((3190,-1685,-230),(-485,-1370,3310),(1630,2890,1435)),1,0,134⟩
/-- Rotation entry 3824 in the panel certificates modulo 241. -/
noncomputable def e241x3824 : Entry :=
  ⟨((3310,-1010,1045),(805,-890,-3410),(1210,3355,-590)),1,0,151⟩
/-- Rotation entry 3825 in the panel certificates modulo 241. -/
noncomputable def e241x3825 : Entry :=
  ⟨((-1930,2885,1010),(-2990,-2030,85),(635,-790,3470)),1,0,164⟩
/-- Rotation entry 3826 in the panel certificates modulo 241. -/
noncomputable def e241x3826 : Entry :=
  ⟨((-1150,1010,3275),(-2885,-2150,-350),(-1850,2725,-1490)),1,0,166⟩
/-- Rotation entry 3827 in the panel certificates modulo 241. -/
noncomputable def e241x3827 : Entry :=
  ⟨((2330,635,2690),(-965,-3110,1570),(-2590,1730,1835)),1,0,168⟩
/-- Rotation entry 3828 in the panel certificates modulo 241. -/
noncomputable def e241x3828 : Entry :=
  ⟨((890,2690,-2245),(1205,-2410,-2410),(3290,155,1490)),1,0,198⟩
/-- Rotation entry 3829 in the panel certificates modulo 241. -/
noncomputable def e241x3829 : Entry :=
  ⟨((790,1090,3355),(-2590,-2155,1310),(2395,-2690,310)),1,0,211⟩
/-- Rotation entry 3830 in the panel certificates modulo 241. -/
noncomputable def e241x3830 : Entry :=
  ⟨((1730,1685,2690),(-610,-2830,2165),(-3115,1490,1070)),1,0,216⟩
/-- Rotation entry 3831 in the panel certificates modulo 241. -/
noncomputable def e241x3831 : Entry :=
  ⟨((790,3355,1090),(-2590,1310,-2155),(2395,310,-2690)),1,0,234⟩
/-- Rotation entry 3832 in the panel certificates modulo 241. -/
noncomputable def e241x3832 : Entry :=
  ⟨((2470,-2165,1510),(-2485,-1210,2330),(890,2630,2315)),1,0,241⟩
/-- Rotation entry 3833 in the panel certificates modulo 241. -/
noncomputable def e241x3833 : Entry :=
  ⟨((-1835,1570,2690),(-1730,-3110,635),(2590,-965,2330)),2,0,26⟩
/-- Rotation entry 3834 in the panel certificates modulo 241. -/
noncomputable def e241x3834 : Entry :=
  ⟨((1835,2690,1570),(1730,635,-3110),(-2590,2330,-965)),2,0,28⟩
/-- Rotation entry 3835 in the panel certificates modulo 241. -/
noncomputable def e241x3835 : Entry :=
  ⟨((635,3110,-1730),(-2330,-965,-2590),(-2690,1570,1835)),2,0,50⟩
/-- Rotation entry 3836 in the panel certificates modulo 241. -/
noncomputable def e241x3836 : Entry :=
  ⟨((3290,-430,1435),(770,-2485,-2510),(-1285,-2590,2170)),2,0,51⟩
/-- Rotation entry 3837 in the panel certificates modulo 241. -/
noncomputable def e241x3837 : Entry :=
  ⟨((-635,-1730,3110),(2330,-2590,-965),(2690,1835,1570)),2,0,52⟩
/-- Rotation entry 3838 in the panel certificates modulo 241. -/
noncomputable def e241x3838 : Entry := ⟨((-1450,3275,490),(-635,250,-3550),(3250,1510,-475)),2,0,58⟩
/-- Rotation entry 3839 in the panel certificates modulo 241. -/
noncomputable def e241x3839 : Entry :=
  ⟨((-1595,3190,590),(1210,1195,-3190),(3010,1210,1595)),2,0,61⟩
/-- Rotation entry 3840 in the panel certificates modulo 241. -/
noncomputable def e241x3840 : Entry :=
  ⟨((3115,1750,-550),(-1750,2510,-1925),(-550,1925,3010)),2,0,91⟩
/-- Rotation entry 3841 in the panel certificates modulo 241. -/
noncomputable def e241x3841 : Entry := ⟨((-1510,3275,250),(475,490,-3550),(3250,1450,635)),2,0,112⟩
/-- Rotation entry 3842 in the panel certificates modulo 241. -/
noncomputable def e241x3842 : Entry :=
  ⟨((1925,2510,1750),(3010,-1925,-550),(-550,-1750,3115)),2,0,123⟩
/-- Rotation entry 3843 in the panel certificates modulo 241. -/
noncomputable def e241x3843 : Entry :=
  ⟨((2165,2630,1210),(2470,-890,-2485),(-1510,2315,-2330)),2,0,127⟩
/-- Rotation entry 3844 in the panel certificates modulo 241. -/
noncomputable def e241x3844 : Entry :=
  ⟨((1310,3365,-170),(-2870,1210,1835),(1765,-530,3110)),2,0,134⟩
/-- Rotation entry 3845 in the panel certificates modulo 241. -/
noncomputable def e241x3845 : Entry :=
  ⟨((770,3290,1285),(-2485,-430,2590),(-2510,1435,-2170)),2,0,135⟩
/-- Rotation entry 3846 in the panel certificates modulo 241. -/
noncomputable def e241x3846 : Entry := ⟨((2450,350,2635),(875,-3490,-350),(2510,875,-2450)),2,0,136⟩
/-- Rotation entry 3847 in the panel certificates modulo 241. -/
noncomputable def e241x3847 : Entry :=
  ⟨((-1925,1750,2510),(-3010,-550,-1925),(550,3115,-1750)),2,0,140⟩
/-- Rotation entry 3848 in the panel certificates modulo 241. -/
noncomputable def e241x3848 : Entry :=
  ⟨((2410,2410,1205),(-155,-1490,3290),(2690,-2245,-890)),2,0,187⟩
/-- Rotation entry 3849 in the panel certificates modulo 241. -/
noncomputable def e241x3849 : Entry := ⟨((3490,910,245),(805,-2390,-2590),(490,-2555,2510)),2,0,196⟩
/-- Rotation entry 3850 in the panel certificates modulo 241. -/
noncomputable def e241x3850 : Entry :=
  ⟨((2690,1730,-1685),(-2165,610,-2830),(-1070,3115,1490)),2,0,219⟩
/-- Rotation entry 3851 in the panel certificates modulo 241. -/
noncomputable def e241x3851 : Entry :=
  ⟨((2990,-1150,1675),(-650,-3365,-1150),(-1925,-650,2990)),2,0,223⟩
/-- Rotation entry 3852 in the panel certificates modulo 241. -/
noncomputable def e241x3852 : Entry :=
  ⟨((2170,2635,1190),(2635,-1190,-2170),(-1190,2170,-2635)),2,0,241⟩
/-- Rotation entry 3853 in the panel certificates modulo 241. -/
noncomputable def e241x3853 : Entry := ⟨((1428,0,3321),(0,-3615,0),(3321,0,-1428)),0,3,2⟩
/-- Rotation entry 3854 in the panel certificates modulo 241. -/
noncomputable def e241x3854 : Entry := ⟨((3324,495,-1332),(-657,3540,-324),(1260,540,3345)),0,3,6⟩
/-- Rotation entry 3855 in the panel certificates modulo 241. -/
noncomputable def e241x3855 : Entry :=
  ⟨((2568,2520,351),(-2340,2535,-1080),(999,-540,-3432)),0,3,13⟩
/-- Rotation entry 3856 in the panel certificates modulo 241. -/
noncomputable def e241x3856 : Entry := ⟨((3276,-1380,657),(1455,2340,-2340),(468,2385,2676)),0,3,14⟩
/-- Rotation entry 3857 in the panel certificates modulo 241. -/
noncomputable def e241x3857 : Entry := ⟨((1980,3015,-240),(-2919,1980,792),(792,-240,3519)),0,3,71⟩
/-- Rotation entry 3858 in the panel certificates modulo 241. -/
noncomputable def e241x3858 : Entry :=
  ⟨((-1953,2520,1704),(-3000,-1260,-1575),(504,2265,-2772)),0,3,78⟩
/-- Rotation entry 3859 in the panel certificates modulo 241. -/
noncomputable def e241x3859 : Entry :=
  ⟨((-1617,1980,2556),(-3060,-1860,-495),(-1044,2385,-2508)),0,3,86⟩
/-- Rotation entry 3860 in the panel certificates modulo 241. -/
noncomputable def e241x3860 : Entry :=
  ⟨((-495,1860,3060),(-2556,1980,-1617),(-2508,-2385,1044)),0,3,93⟩
/-- Rotation entry 3861 in the panel certificates modulo 241. -/
noncomputable def e241x3861 : Entry :=
  ⟨((2808,1185,-1944),(-1575,3240,-300),(1644,1080,3033)),0,3,99⟩
/-- Rotation entry 3862 in the panel certificates modulo 241. -/
noncomputable def e241x3862 : Entry :=
  ⟨((3519,-240,-792),(-240,3015,-1980),(792,1980,2919)),0,3,108⟩
/-- Rotation entry 3863 in the panel certificates modulo 241. -/
noncomputable def e241x3863 : Entry :=
  ⟨((2913,720,2016),(1440,1860,-2745),(1584,-3015,-1212)),0,3,111⟩
/-- Rotation entry 3864 in the panel certificates modulo 241. -/
noncomputable def e241x3864 : Entry :=
  ⟨((3015,1440,1380),(996,1080,-3303),(-1728,3135,504)),0,3,120⟩
/-- Rotation entry 3865 in the panel certificates modulo 241. -/
noncomputable def e241x3865 : Entry :=
  ⟨((3015,540,-1920),(-1692,2535,-1944),(1056,2520,2367)),0,3,121⟩
/-- Rotation entry 3866 in the panel certificates modulo 241. -/
noncomputable def e241x3866 : Entry :=
  ⟨((1188,3345,-684),(-516,-540,-3537),(3375,-1260,-300)),0,3,129⟩
/-- Rotation entry 3867 in the panel certificates modulo 241. -/
noncomputable def e241x3867 : Entry :=
  ⟨((3456,705,792),(1017,-1440,-3156),(300,-3240,1575)),0,3,131⟩
/-- Rotation entry 3868 in the panel certificates modulo 241. -/
noncomputable def e241x3868 : Entry :=
  ⟨((3375,1260,300),(828,-1455,-3204),(-996,3060,-1647)),0,3,132⟩
/-- Rotation entry 3869 in the panel certificates modulo 241. -/
noncomputable def e241x3869 : Entry :=
  ⟨((1692,2535,1944),(1056,-2520,2367),(3015,-540,-1920)),0,3,146⟩
/-- Rotation entry 3870 in the panel certificates modulo 241. -/
noncomputable def e241x3870 : Entry :=
  ⟨((2745,2340,240),(-624,1080,-3393),(2268,-2535,-1224)),0,3,152⟩
/-- Rotation entry 3871 in the panel certificates modulo 241. -/
noncomputable def e241x3871 : Entry :=
  ⟨((240,3015,1980),(-3519,-240,792),(-792,1980,-2919)),0,3,155⟩
/-- Rotation entry 3872 in the panel certificates modulo 241. -/
noncomputable def e241x3872 : Entry :=
  ⟨((-2772,2265,-504),(-1575,-1260,3000),(1704,2520,1953)),0,3,160⟩
/-- Rotation entry 3873 in the panel certificates modulo 241. -/
noncomputable def e241x3873 : Entry := ⟨((300,-1260,3375),(3537,-540,-516),(684,3345,1188)),0,3,162⟩
/-- Rotation entry 3874 in the panel certificates modulo 241. -/
noncomputable def e241x3874 : Entry :=
  ⟨((2556,1980,1617),(2508,-2385,-1044),(495,1860,-3060)),0,3,166⟩
/-- Rotation entry 3875 in the panel certificates modulo 241. -/
noncomputable def e241x3875 : Entry :=
  ⟨((-540,3015,1920),(1728,1920,-2529),(3129,-540,1728)),0,3,167⟩
/-- Rotation entry 3876 in the panel certificates modulo 241. -/
noncomputable def e241x3876 : Entry :=
  ⟨((-1860,3015,-720),(-2232,-720,2751),(2151,1860,2232)),0,3,168⟩
/-- Rotation entry 3877 in the panel certificates modulo 241. -/
noncomputable def e241x3877 : Entry :=
  ⟨((2751,-720,2232),(720,-3015,-1860),(2232,1860,-2151)),0,3,175⟩
/-- Rotation entry 3878 in the panel certificates modulo 241. -/
noncomputable def e241x3878 : Entry :=
  ⟨((135,3060,1920),(-1548,1785,-2736),(-3264,-720,1377)),0,3,178⟩
/-- Rotation entry 3879 in the panel certificates modulo 241. -/
noncomputable def e241x3879 : Entry := ⟨((57,3600,324),(-3024,225,-1968),(1980,240,-3015)),0,3,180⟩
/-- Rotation entry 3880 in the panel certificates modulo 241. -/
noncomputable def e241x3880 : Entry :=
  ⟨((2385,2340,-1380),(-2676,2340,-657),(468,1455,3276)),0,3,185⟩
/-- Rotation entry 3881 in the panel certificates modulo 241. -/
noncomputable def e241x3881 : Entry := ⟨((159,3600,288),(-288,300,-3591),(-3600,135,300)),0,3,188⟩
/-- Rotation entry 3882 in the panel certificates modulo 241. -/
noncomputable def e241x3882 : Entry :=
  ⟨((1728,2700,1671),(2079,-2400,1728),(2400,135,-2700)),0,3,194⟩
/-- Rotation entry 3883 in the panel certificates modulo 241. -/
noncomputable def e241x3883 : Entry := ⟨((3528,720,321),(729,-3540,-72),(300,135,-3600)),0,3,198⟩
/-- Rotation entry 3884 in the panel certificates modulo 241. -/
noncomputable def e241x3884 : Entry := ⟨((288,3600,-159),(-3591,300,288),(-300,-135,-3600)),0,3,200⟩
/-- Rotation entry 3885 in the panel certificates modulo 241. -/
noncomputable def e241x3885 : Entry :=
  ⟨((1881,3060,-408),(3060,-1785,720),(408,-720,-3519)),0,3,212⟩
/-- Rotation entry 3886 in the panel certificates modulo 241. -/
noncomputable def e241x3886 : Entry :=
  ⟨((-1785,3060,-720),(1548,135,-3264),(2736,1920,1377)),0,3,215⟩
/-- Rotation entry 3887 in the panel certificates modulo 241. -/
noncomputable def e241x3887 : Entry :=
  ⟨((1785,1260,-2880),(2016,-3000,-63),(2412,1575,2184)),0,3,221⟩
/-- Rotation entry 3888 in the panel certificates modulo 241. -/
noncomputable def e241x3888 : Entry :=
  ⟨((3060,1260,-1455),(1647,-300,3204),(-996,3375,828)),0,3,227⟩
/-- Rotation entry 3889 in the panel certificates modulo 241. -/
noncomputable def e241x3889 : Entry :=
  ⟨((2079,2880,-672),(672,-1260,-3321),(-2880,1785,-1260)),0,3,228⟩
/-- Rotation entry 3890 in the panel certificates modulo 241. -/
noncomputable def e241x3890 : Entry := ⟨((1260,540,3345),(3375,-516,-1188),(300,3537,-684)),0,5,6⟩
/-- Rotation entry 3891 in the panel certificates modulo 241. -/
noncomputable def e241x3891 : Entry :=
  ⟨((1185,1080,3240),(-3240,-729,1428),(1080,-3372,729)),0,5,30⟩
/-- Rotation entry 3892 in the panel certificates modulo 241. -/
noncomputable def e241x3892 : Entry :=
  ⟨((3240,-705,-1440),(-300,-3456,1017),(1575,792,3156)),0,5,32⟩
/-- Rotation entry 3893 in the panel certificates modulo 241. -/
noncomputable def e241x3893 : Entry := ⟨((2340,1455,2340),(2385,468,-2676),(1380,-3276,657)),0,5,35⟩
/-- Rotation entry 3894 in the panel certificates modulo 241. -/
noncomputable def e241x3894 : Entry := ⟨((540,3432,-999),(2535,-1080,-2340),(2520,351,2568)),0,5,37⟩
/-- Rotation entry 3895 in the panel certificates modulo 241. -/
noncomputable def e241x3895 : Entry := ⟨((2535,540,2520),(1080,-3432,-351),(2340,999,-2568)),0,5,42⟩
/-- Rotation entry 3896 in the panel certificates modulo 241. -/
noncomputable def e241x3896 : Entry := ⟨((540,-1260,3345),(495,-3324,-1332),(3540,657,-324)),0,5,48⟩
/-- Rotation entry 3897 in the panel certificates modulo 241. -/
noncomputable def e241x3897 : Entry :=
  ⟨((1440,705,3240),(1860,-3096,-153),(-2745,-1728,1596)),0,5,49⟩
/-- Rotation entry 3898 in the panel certificates modulo 241. -/
noncomputable def e241x3898 : Entry :=
  ⟨((-1440,2745,1860),(-705,1728,-3096),(3240,1596,153)),0,5,118⟩
/-- Rotation entry 3899 in the panel certificates modulo 241. -/
noncomputable def e241x3899 : Entry :=
  ⟨((2265,504,2772),(-1260,-3000,1575),(-2520,1953,1704)),0,5,127⟩
/-- Rotation entry 3900 in the panel certificates modulo 241. -/
noncomputable def e241x3900 : Entry :=
  ⟨((2880,63,2184),(-1785,-2016,2412),(1260,-3000,-1575)),0,5,132⟩
/-- Rotation entry 3901 in the panel certificates modulo 241. -/
noncomputable def e241x3901 : Entry :=
  ⟨((-1440,3312,-159),(-3015,-1380,-1440),(-1380,-441,3312)),0,5,135⟩
/-- Rotation entry 3902 in the panel certificates modulo 241. -/
noncomputable def e241x3902 : Entry := ⟨((-1980,2919,792),(240,-792,3519),(3015,1980,240)),0,5,136⟩
/-- Rotation entry 3903 in the panel certificates modulo 241. -/
noncomputable def e241x3903 : Entry :=
  ⟨((3015,1860,-720),(-1860,2151,-2232),(-720,2232,2751)),0,5,140⟩
/-- Rotation entry 3904 in the panel certificates modulo 241. -/
noncomputable def e241x3904 : Entry :=
  ⟨((1920,2529,-1728),(-540,-1728,-3129),(-3015,1920,-540)),0,5,147⟩
/-- Rotation entry 3905 in the panel certificates modulo 241. -/
noncomputable def e241x3905 : Entry :=
  ⟨((2340,2676,-657),(-1455,468,-3276),(-2340,2385,1380)),0,5,151⟩
/-- Rotation entry 3906 in the panel certificates modulo 241. -/
noncomputable def e241x3906 : Entry := ⟨((135,3600,300),(300,288,-3591),(-3600,159,-288)),0,5,194⟩
/-- Rotation entry 3907 in the panel certificates modulo 241. -/
noncomputable def e241x3907 : Entry :=
  ⟨((2385,-300,2700),(1380,-2961,-1548),(2340,2052,-1839)),0,5,196⟩
/-- Rotation entry 3908 in the panel certificates modulo 241. -/
noncomputable def e241x3908 : Entry :=
  ⟨((135,2700,-2400),(-2700,1671,1728),(2400,1728,2079)),0,5,206⟩
/-- Rotation entry 3909 in the panel certificates modulo 241. -/
noncomputable def e241x3909 : Entry := ⟨((-135,3600,-300),(3540,72,-729),(720,321,3528)),0,5,209⟩
/-- Rotation entry 3910 in the panel certificates modulo 241. -/
noncomputable def e241x3910 : Entry :=
  ⟨((-135,3264,-1548),(3060,-720,-1785),(1920,1377,2736)),0,5,211⟩
/-- Rotation entry 3911 in the panel certificates modulo 241. -/
noncomputable def e241x3911 : Entry :=
  ⟨((135,1548,3264),(-3060,1785,-720),(1920,2736,-1377)),0,5,212⟩
/-- Rotation entry 3912 in the panel certificates modulo 241. -/
noncomputable def e241x3912 : Entry :=
  ⟨((495,3156,-1692),(3060,-1260,-1455),(1860,1233,2844)),0,5,220⟩
/-- Rotation entry 3913 in the panel certificates modulo 241. -/
noncomputable def e241x3913 : Entry :=
  ⟨((-300,3204,1647),(-3375,-828,996),(1260,-1455,3060)),0,5,224⟩
/-- Rotation entry 3914 in the panel certificates modulo 241. -/
noncomputable def e241x3914 : Entry := ⟨((1260,3060,1455),(-3375,996,828),(300,-1647,3204)),0,5,228⟩
/-- Rotation entry 3915 in the panel certificates modulo 241. -/
noncomputable def e241x3915 : Entry :=
  ⟨((3375,-828,996),(-300,-3204,-1647),(1260,1455,-3060)),0,5,229⟩
/-- Rotation entry 3916 in the panel certificates modulo 241. -/
noncomputable def e241x3916 : Entry :=
  ⟨((-1575,2184,2412),(-3000,63,-2016),(-1260,-2880,1785)),0,5,234⟩
/-- Rotation entry 3917 in the panel certificates modulo 241. -/
noncomputable def e241x3917 : Entry :=
  ⟨((1860,-2385,1980),(-3060,-1044,1617),(495,2508,2556)),0,6,152⟩
/-- Rotation entry 3918 in the panel certificates modulo 241. -/
noncomputable def e241x3918 : Entry := ⟨((-135,-300,3600),(3540,-729,72),(720,3528,321)),0,6,191⟩
/-- Rotation entry 3919 in the panel certificates modulo 241. -/
noncomputable def e241x3919 : Entry :=
  ⟨((2385,2700,-300),(1380,-1548,-2961),(2340,-1839,2052)),0,6,200⟩
/-- Rotation entry 3920 in the panel certificates modulo 241. -/
noncomputable def e241x3920 : Entry := ⟨((1260,1455,3060),(-3375,828,996),(300,3204,-1647)),0,6,215⟩
/-- Rotation entry 3921 in the panel certificates modulo 241. -/
noncomputable def e241x3921 : Entry :=
  ⟨((135,3264,1548),(-3060,-720,1785),(1920,-1377,2736)),0,6,232⟩
/-- Rotation entry 3922 in the panel certificates modulo 241. -/
noncomputable def e241x3922 : Entry :=
  ⟨((2290,2302,-1589),(910,-2555,-2390),(-2645,1114,-2198)),1,5,146⟩
/-- Rotation entry 3923 in the panel certificates modulo 241. -/
noncomputable def e241x3923 : Entry :=
  ⟨((181,3550,-658),(-1750,-490,-3125),(-3158,475,1694)),2,3,15⟩
/-- Rotation entry 3924 in the panel certificates modulo 241. -/
noncomputable def e241x3924 : Entry :=
  ⟨((2378,2645,646),(-1870,2210,-2165),(1979,-1090,-2822)),2,3,113⟩
/-- Rotation entry 3925 in the panel certificates modulo 241. -/
noncomputable def e241x3925 : Entry :=
  ⟨((1579,2170,-2422),(-3122,1765,-454),(910,2290,2645)),2,3,191⟩
/-- Rotation entry 3926 in the panel certificates modulo 241. -/
noncomputable def e241x3926 : Entry :=
  ⟨((890,3290,-1205),(-805,-1018,-3374),(3410,-1099,-482)),2,5,1⟩
/-- Rotation entry 3927 in the panel certificates modulo 241. -/
noncomputable def e241x3927 : Entry :=
  ⟨((2155,2602,1286),(2690,-1189,-2102),(1090,-2210,2645)),2,5,164⟩
/-- Rotation entry 3928 in the panel certificates modulo 241. -/
noncomputable def e241x3928 : Entry :=
  ⟨((1260,2265,-2520),(-540,-2520,-2535),(-3345,1260,-540)),0,0,58⟩
/-- Rotation entry 3929 in the panel certificates modulo 241. -/
noncomputable def e241x3929 : Entry :=
  ⟨((1260,-300,3375),(-3000,1575,1260),(1575,3240,-300)),0,0,102⟩
/-- Rotation entry 3930 in the panel certificates modulo 241. -/
noncomputable def e241x3930 : Entry :=
  ⟨((1490,1850,2725),(-3275,1150,1010),(-350,-2885,2150)),2,0,83⟩
/-- Rotation entry 3931 in the panel certificates modulo 241. -/
noncomputable def e241x3931 : Entry := ⟨((110,155,3610),(1195,-3410,110),(3410,1190,-155)),2,0,153⟩
/-- Rotation entry 3932 in the panel certificates modulo 241. -/
noncomputable def e241x3932 : Entry :=
  ⟨((2870,1310,1765),(1835,170,-3110),(1210,-3365,530)),2,0,163⟩
/-- Rotation entry 3933 in the panel certificates modulo 241. -/
noncomputable def e241x3933 : Entry :=
  ⟨((2330,2690,-635),(2590,-1835,1730),(-965,1570,3110)),2,0,169⟩
/-- Rotation entry 3934 in the panel certificates modulo 241. -/
noncomputable def e241x3934 : Entry := ⟨((1260,540,3345),(-3324,-495,1332),(-657,3540,-324)),0,3,6⟩
/-- Rotation entry 3935 in the panel certificates modulo 241. -/
noncomputable def e241x3935 : Entry :=
  ⟨((-2340,2535,-1080),(-2568,-2520,-351),(-999,540,3432)),0,3,13⟩
/-- Rotation entry 3936 in the panel certificates modulo 241. -/
noncomputable def e241x3936 : Entry :=
  ⟨((2535,2340,-1080),(2268,-2745,-624),(1224,240,3393)),0,3,45⟩
/-- Rotation entry 3937 in the panel certificates modulo 241. -/
noncomputable def e241x3937 : Entry :=
  ⟨((-3135,1440,1080),(-504,1380,-3303),(1728,3015,996)),0,3,49⟩
/-- Rotation entry 3938 in the panel certificates modulo 241. -/
noncomputable def e241x3938 : Entry :=
  ⟨((-729,3240,-1428),(-3372,-1080,-729),(1080,-1185,-3240)),0,3,52⟩
/-- Rotation entry 3939 in the panel certificates modulo 241. -/
noncomputable def e241x3939 : Entry :=
  ⟨((3135,1440,-1080),(-1728,3015,-996),(504,1380,3303)),0,3,55⟩
/-- Rotation entry 3940 in the panel certificates modulo 241. -/
noncomputable def e241x3940 : Entry :=
  ⟨((1575,1260,3000),(-2412,-1785,2016),(-2184,2880,-63)),0,3,77⟩
/-- Rotation entry 3941 in the panel certificates modulo 241. -/
noncomputable def e241x3941 : Entry :=
  ⟨((-657,2340,2676),(-3276,-1455,468),(-1380,2340,-2385)),0,3,119⟩
/-- Rotation entry 3942 in the panel certificates modulo 241. -/
noncomputable def e241x3942 : Entry :=
  ⟨((-1380,2385,2340),(-2961,300,-2052),(1548,2700,-1839)),0,3,126⟩
/-- Rotation entry 3943 in the panel certificates modulo 241. -/
noncomputable def e241x3943 : Entry :=
  ⟨((153,3240,1596),(1860,-1440,2745),(-3096,-705,1728)),0,3,181⟩
/-- Rotation entry 3944 in the panel certificates modulo 241. -/
noncomputable def e241x3944 : Entry :=
  ⟨((2001,1980,-2268),(-1332,-1860,-2799),(2700,-2385,300)),0,3,208⟩
/-- Rotation entry 3945 in the panel certificates modulo 241. -/
noncomputable def e241x3945 : Entry := ⟨((-321,-720,3528),(-3600,135,-300),(72,3540,729)),0,3,210⟩
/-- Rotation entry 3946 in the panel certificates modulo 241. -/
noncomputable def e241x3946 : Entry :=
  ⟨((-1377,1920,2736),(-3264,-135,-1548),(-720,-3060,1785)),0,3,223⟩
/-- Rotation entry 3947 in the panel certificates modulo 241. -/
noncomputable def e241x3947 : Entry :=
  ⟨((1785,1548,-2736),(3060,-135,1920),(-720,3264,1377)),0,5,164⟩
/-- Rotation entry 3948 in the panel certificates modulo 241. -/
noncomputable def e241x3948 : Entry :=
  ⟨((2198,2390,-1589),(1114,-2555,-2302),(2645,-910,2290)),2,3,203⟩
/-- Rotation entry 3949 in the panel certificates modulo 241. -/
noncomputable def e241x3949 : Entry := ⟨((490,1450,3275),(2555,-2458,706),(2510,2219,-1358)),2,5,40⟩
/-- Rotation entry 3950 in the panel certificates modulo 241. -/
noncomputable def e241x3950 : Entry := ⟨((720,1860,3015),(-3540,495,540),(-135,-3060,1920)),0,0,84⟩
/-- Rotation entry 3951 in the panel certificates modulo 241. -/
noncomputable def e241x3951 : Entry :=
  ⟨((2410,-155,2690),(-1205,-3290,890),(-2410,1490,2245)),2,0,65⟩
/-- Rotation entry 3952 in the panel certificates modulo 241. -/
noncomputable def e241x3952 : Entry := ⟨((310,-965,3470),(-3530,610,485),(715,3430,890)),2,0,70⟩
/-- Rotation entry 3953 in the panel certificates modulo 241. -/
noncomputable def e241x3953 : Entry := ⟨((-3610,155,-110),(155,1190,-3410),(110,3410,1195)),2,0,72⟩
/-- Rotation entry 3954 in the panel certificates modulo 241. -/
noncomputable def e241x3954 : Entry :=
  ⟨((-110,3610,155),(-1195,110,-3410),(-3410,-155,1190)),2,0,103⟩
/-- Rotation entry 3955 in the panel certificates modulo 241. -/
noncomputable def e241x3955 : Entry :=
  ⟨((530,3365,1210),(-3110,-170,1835),(-1765,1310,-2870)),2,0,124⟩
/-- Rotation entry 3956 in the panel certificates modulo 241. -/
noncomputable def e241x3956 : Entry :=
  ⟨((3010,1870,-715),(715,-2210,-2770),(-1870,2165,-2210)),2,0,139⟩
/-- Rotation entry 3957 in the panel certificates modulo 241. -/
noncomputable def e241x3957 : Entry := ⟨((1190,3410,-155),(3410,-1195,-110),(155,110,3610)),2,0,142⟩
/-- Rotation entry 3958 in the panel certificates modulo 241. -/
noncomputable def e241x3958 : Entry := ⟨((1510,250,3275),(-475,-3550,490),(-3250,635,1450)),2,0,143⟩
/-- Rotation entry 3959 in the panel certificates modulo 241. -/
noncomputable def e241x3959 : Entry :=
  ⟨((-3310,1370,-485),(-230,-1685,-3190),(1435,2890,-1630)),2,0,162⟩
/-- Rotation entry 3960 in the panel certificates modulo 241. -/
noncomputable def e241x3960 : Entry :=
  ⟨((-790,3470,-635),(-2030,85,2990),(-2885,-1010,-1930)),2,0,174⟩
/-- Rotation entry 3961 in the panel certificates modulo 241. -/
noncomputable def e241x3961 : Entry :=
  ⟨((-657,3540,-324),(3324,495,-1332),(-1260,-540,-3345)),0,3,6⟩
/-- Rotation entry 3962 in the panel certificates modulo 241. -/
noncomputable def e241x3962 : Entry :=
  ⟨((-3033,1080,1644),(-300,-3240,1575),(1944,1185,2808)),0,3,130⟩
/-- Rotation entry 3963 in the panel certificates modulo 241. -/
noncomputable def e241x3963 : Entry :=
  ⟨((-300,3240,-1575),(-3456,-705,-792),(-1017,1440,3156)),0,3,131⟩
/-- Rotation entry 3964 in the panel certificates modulo 241. -/
noncomputable def e241x3964 : Entry :=
  ⟨((2700,2385,-300),(1839,-2340,-2052),(-1548,1380,-2961)),0,3,205⟩
/-- Rotation entry 3965 in the panel certificates modulo 241. -/
noncomputable def e241x3965 : Entry :=
  ⟨((1377,1920,-2736),(3264,-135,1548),(-720,3060,1785)),0,3,216⟩
/-- Rotation entry 3966 in the panel certificates modulo 241. -/
noncomputable def e241x3966 : Entry :=
  ⟨((2412,1575,2184),(2016,-3000,-63),(1785,1260,-2880)),0,3,221⟩
/-- Rotation entry 3967 in the panel certificates modulo 241. -/
noncomputable def e241x3967 : Entry := ⟨((-720,1785,3060),(408,-3060,1881),(3519,720,408)),0,3,226⟩
/-- Rotation entry 3968 in the panel certificates modulo 241. -/
noncomputable def e241x3968 : Entry :=
  ⟨((-2412,1575,-2184),(1785,-1260,-2880),(2016,3000,-63)),0,3,230⟩
/-- Rotation entry 3969 in the panel certificates modulo 241. -/
noncomputable def e241x3969 : Entry :=
  ⟨((-495,2556,2508),(-3060,-1617,1044),(1860,-1980,2385)),0,5,107⟩
/-- Rotation entry 3970 in the panel certificates modulo 241. -/
noncomputable def e241x3970 : Entry :=
  ⟨((1860,3060,-495),(2385,-1044,2508),(-1980,1617,2556)),0,5,113⟩
/-- Rotation entry 3971 in the panel certificates modulo 241. -/
noncomputable def e241x3971 : Entry :=
  ⟨((1860,495,3060),(2385,-2508,-1044),(1980,2556,-1617)),0,5,121⟩
/-- Rotation entry 3972 in the panel certificates modulo 241. -/
noncomputable def e241x3972 : Entry := ⟨((-3550,635,250),(86,1730,-3173),(677,3110,1714)),2,3,40⟩
/-- Rotation entry 3973 in the panel certificates modulo 241. -/
noncomputable def e241x3973 : Entry := ⟨((3355,310,1310),(-1346,715,3278),(-22,3530,-779)),2,3,208⟩
/-- Rotation entry 3974 in the panel certificates modulo 241. -/
noncomputable def e241x3974 : Entry := ⟨((-720,1860,3015),(3540,495,540),(135,-3060,1920)),0,0,89⟩
/-- Rotation entry 3975 in the panel certificates modulo 241. -/
noncomputable def e241x3975 : Entry :=
  ⟨((-1260,-300,3375),(3000,1575,1260),(-1575,3240,-300)),0,0,99⟩
/-- Rotation entry 3976 in the panel certificates modulo 241. -/
noncomputable def e241x3976 : Entry :=
  ⟨((1835,1570,2690),(1730,-3110,635),(-2590,-965,2330)),3,0,31⟩
/-- Rotation entry 3977 in the panel certificates modulo 241. -/
noncomputable def e241x3977 : Entry :=
  ⟨((-635,3110,-1730),(2330,-965,-2590),(2690,1570,1835)),3,0,55⟩
/-- Rotation entry 3978 in the panel certificates modulo 241. -/
noncomputable def e241x3978 : Entry :=
  ⟨((-2410,-155,2690),(1205,-3290,890),(2410,1490,2245)),3,0,65⟩
/-- Rotation entry 3979 in the panel certificates modulo 241. -/
noncomputable def e241x3979 : Entry := ⟨((3610,155,-110),(-155,1190,-3410),(-110,3410,1195)),3,0,69⟩
/-- Rotation entry 3980 in the panel certificates modulo 241. -/
noncomputable def e241x3980 : Entry := ⟨((-310,-965,3470),(3530,610,485),(-715,3430,890)),3,0,71⟩
/-- Rotation entry 3981 in the panel certificates modulo 241. -/
noncomputable def e241x3981 : Entry := ⟨((110,3610,155),(1195,110,-3410),(3410,-155,1190)),3,0,110⟩
/-- Rotation entry 3982 in the panel certificates modulo 241. -/
noncomputable def e241x3982 : Entry :=
  ⟨((-530,3365,1210),(3110,-170,1835),(1765,1310,-2870)),3,0,113⟩
/-- Rotation entry 3983 in the panel certificates modulo 241. -/
noncomputable def e241x3983 : Entry := ⟨((1510,3275,250),(-475,490,-3550),(-3250,1450,635)),3,0,125⟩
/-- Rotation entry 3984 in the panel certificates modulo 241. -/
noncomputable def e241x3984 : Entry := ⟨((-1510,250,3275),(475,-3550,490),(3250,635,1450)),3,0,142⟩
/-- Rotation entry 3985 in the panel certificates modulo 241. -/
noncomputable def e241x3985 : Entry :=
  ⟨((-1190,3410,-155),(-3410,-1195,-110),(-155,110,3610)),3,0,143⟩
/-- Rotation entry 3986 in the panel certificates modulo 241. -/
noncomputable def e241x3986 : Entry :=
  ⟨((-3010,1870,-715),(-715,-2210,-2770),(1870,2165,-2210)),3,0,146⟩
/-- Rotation entry 3987 in the panel certificates modulo 241. -/
noncomputable def e241x3987 : Entry :=
  ⟨((-110,155,3610),(-1195,-3410,110),(-3410,1190,-155)),3,0,156⟩
/-- Rotation entry 3988 in the panel certificates modulo 241. -/
noncomputable def e241x3988 : Entry :=
  ⟨((3310,1370,-485),(230,-1685,-3190),(-1435,2890,-1630)),3,0,159⟩
/-- Rotation entry 3989 in the panel certificates modulo 241. -/
noncomputable def e241x3989 : Entry :=
  ⟨((-2330,2690,-635),(-2590,-1835,1730),(965,1570,3110)),3,0,164⟩
/-- Rotation entry 3990 in the panel certificates modulo 241. -/
noncomputable def e241x3990 : Entry := ⟨((790,3470,-635),(2030,85,2990),(2885,-1010,-1930)),3,0,175⟩
/-- Rotation entry 3991 in the panel certificates modulo 241. -/
noncomputable def e241x3991 : Entry :=
  ⟨((-2410,2410,1205),(155,-1490,3290),(-2690,-2245,-890)),3,0,194⟩
/-- Rotation entry 3992 in the panel certificates modulo 241. -/
noncomputable def e241x3992 : Entry :=
  ⟨((-2170,2635,1190),(-2635,-1190,-2170),(1190,2170,-2635)),3,0,240⟩
/-- Rotation entry 3993 in the panel certificates modulo 241. -/
noncomputable def e241x3993 : Entry :=
  ⟨((657,3540,-324),(-3324,495,-1332),(1260,-540,-3345)),0,2,11⟩
/-- Rotation entry 3994 in the panel certificates modulo 241. -/
noncomputable def e241x3994 : Entry := ⟨((2340,2535,-1080),(2568,-2520,-351),(999,540,3432)),0,2,16⟩
/-- Rotation entry 3995 in the panel certificates modulo 241. -/
noncomputable def e241x3995 : Entry :=
  ⟨((-2535,2340,-1080),(-2268,-2745,-624),(-1224,240,3393)),0,2,36⟩
/-- Rotation entry 3996 in the panel certificates modulo 241. -/
noncomputable def e241x3996 : Entry :=
  ⟨((-3135,1440,-1080),(1728,3015,-996),(-504,1380,3303)),0,2,50⟩
/-- Rotation entry 3997 in the panel certificates modulo 241. -/
noncomputable def e241x3997 : Entry :=
  ⟨((729,3240,-1428),(3372,-1080,-729),(-1080,-1185,-3240)),0,2,53⟩
/-- Rotation entry 3998 in the panel certificates modulo 241. -/
noncomputable def e241x3998 : Entry :=
  ⟨((-1575,1260,3000),(2412,-1785,2016),(2184,2880,-63)),0,2,80⟩
/-- Rotation entry 3999 in the panel certificates modulo 241. -/
noncomputable def e241x3999 : Entry :=
  ⟨((-3015,1440,1380),(-996,1080,-3303),(1728,3135,504)),0,2,117⟩
/-- Rotation entry 4000 in the panel certificates modulo 241. -/
noncomputable def e241x4000 : Entry :=
  ⟨((300,3240,-1575),(3456,-705,-792),(1017,1440,3156)),0,2,130⟩
/-- Rotation entry 4001 in the panel certificates modulo 241. -/
noncomputable def e241x4001 : Entry :=
  ⟨((3033,1080,1644),(300,-3240,1575),(-1944,1185,2808)),0,2,131⟩
/-- Rotation entry 4002 in the panel certificates modulo 241. -/
noncomputable def e241x4002 : Entry :=
  ⟨((-1692,2535,1944),(-1056,-2520,2367),(-3015,-540,-1920)),0,2,139⟩
/-- Rotation entry 4003 in the panel certificates modulo 241. -/
noncomputable def e241x4003 : Entry := ⟨((-57,3600,324),(3024,225,-1968),(-1980,240,-3015)),0,2,185⟩
/-- Rotation entry 4004 in the panel certificates modulo 241. -/
noncomputable def e241x4004 : Entry := ⟨((-159,3600,288),(288,300,-3591),(3600,135,300)),0,2,193⟩
/-- Rotation entry 4005 in the panel certificates modulo 241. -/
noncomputable def e241x4005 : Entry := ⟨((321,-720,3528),(3600,135,-300),(-72,3540,729)),0,2,203⟩
/-- Rotation entry 4006 in the panel certificates modulo 241. -/
noncomputable def e241x4006 : Entry :=
  ⟨((-2700,2385,-300),(-1839,-2340,-2052),(1548,1380,-2961)),0,2,208⟩
/-- Rotation entry 4007 in the panel certificates modulo 241. -/
noncomputable def e241x4007 : Entry :=
  ⟨((-2412,1575,2184),(-2016,-3000,-63),(-1785,1260,-2880)),0,2,216⟩
/-- Rotation entry 4008 in the panel certificates modulo 241. -/
noncomputable def e241x4008 : Entry :=
  ⟨((-1377,1920,-2736),(-3264,-135,1548),(720,3060,1785)),0,2,221⟩
/-- Rotation entry 4009 in the panel certificates modulo 241. -/
noncomputable def e241x4009 : Entry :=
  ⟨((2412,1575,-2184),(-1785,-1260,-2880),(-2016,3000,-63)),0,2,223⟩
/-- Rotation entry 4010 in the panel certificates modulo 241. -/
noncomputable def e241x4010 : Entry :=
  ⟨((-2079,2880,-672),(-672,-1260,-3321),(2880,1785,-1260)),0,2,225⟩
/-- Rotation entry 4011 in the panel certificates modulo 241. -/
noncomputable def e241x4011 : Entry :=
  ⟨((-3060,1260,-1455),(1647,300,-3204),(996,3375,828)),0,2,226⟩
/-- Rotation entry 4012 in the panel certificates modulo 241. -/
noncomputable def e241x4012 : Entry := ⟨((720,1785,3060),(-408,-3060,1881),(-3519,720,408)),0,2,227⟩
/-- Rotation entry 4013 in the panel certificates modulo 241. -/
noncomputable def e241x4013 : Entry :=
  ⟨((1377,1920,2736),(3264,-135,-1548),(720,-3060,1785)),0,2,230⟩
/-- Rotation entry 4014 in the panel certificates modulo 241. -/
noncomputable def e241x4014 : Entry :=
  ⟨((495,2556,2508),(3060,-1617,1044),(-1860,-1980,2385)),0,5,106⟩
/-- Rotation entry 4015 in the panel certificates modulo 241. -/
noncomputable def e241x4015 : Entry :=
  ⟨((-1860,495,3060),(-2385,-2508,-1044),(-1980,2556,-1617)),0,5,116⟩
/-- Rotation entry 4016 in the panel certificates modulo 241. -/
noncomputable def e241x4016 : Entry :=
  ⟨((-1860,3060,-495),(-2385,-1044,2508),(1980,1617,2556)),0,5,124⟩
/-- Rotation entry 4017 in the panel certificates modulo 241. -/
noncomputable def e241x4017 : Entry :=
  ⟨((-1785,1548,-2736),(-3060,-135,1920),(720,3264,1377)),0,5,169⟩
/-- Rotation entry 4018 in the panel certificates modulo 241. -/
noncomputable def e241x4018 : Entry := ⟨((3550,635,250),(-86,1730,-3173),(-677,3110,1714)),3,2,41⟩
/-- Rotation entry 4019 in the panel certificates modulo 241. -/
noncomputable def e241x4019 : Entry :=
  ⟨((-1579,2170,-2422),(3122,1765,-454),(-910,2290,2645)),3,2,190⟩
/-- Rotation entry 4020 in the panel certificates modulo 241. -/
noncomputable def e241x4020 : Entry := ⟨((-3355,310,1310),(1346,715,3278),(22,3530,-779)),3,2,205⟩
/-- Rotation entry 4021 in the panel certificates modulo 241. -/
noncomputable def e241x4021 : Entry :=
  ⟨((-1440,1080,3135),(-3240,-1185,-1080),(705,-3240,1440)),0,0,23⟩
/-- Rotation entry 4022 in the panel certificates modulo 241. -/
noncomputable def e241x4022 : Entry :=
  ⟨((540,1260,3345),(-2520,-2265,1260),(-2535,2520,-540)),0,0,34⟩
/-- Rotation entry 4023 in the panel certificates modulo 241. -/
noncomputable def e241x4023 : Entry :=
  ⟨((-1260,2265,-2520),(540,-2520,-2535),(3345,1260,-540)),0,0,63⟩
/-- Rotation entry 4024 in the panel certificates modulo 241. -/
noncomputable def e241x4024 : Entry :=
  ⟨((-540,2520,-2535),(3345,1260,540),(-1260,2265,2520)),0,0,64⟩
/-- Rotation entry 4025 in the panel certificates modulo 241. -/
noncomputable def e241x4025 : Entry := ⟨((1920,3060,135),(540,-495,3540),(-3015,1860,720)),0,0,115⟩
/-- Rotation entry 4026 in the panel certificates modulo 241. -/
noncomputable def e241x4026 : Entry :=
  ⟨((1595,3190,590),(-1210,1195,-3190),(-3010,1210,1595)),3,0,60⟩
/-- Rotation entry 4027 in the panel certificates modulo 241. -/
noncomputable def e241x4027 : Entry :=
  ⟨((-1490,1850,2725),(3275,1150,1010),(350,-2885,2150)),3,0,90⟩
/-- Rotation entry 4028 in the panel certificates modulo 241. -/
noncomputable def e241x4028 : Entry :=
  ⟨((-2870,1310,1765),(-1835,170,-3110),(-1210,-3365,530)),3,0,170⟩
/-- Rotation entry 4029 in the panel certificates modulo 241. -/
noncomputable def e241x4029 : Entry :=
  ⟨((-3490,910,245),(-805,-2390,-2590),(-490,-2555,2510)),3,0,197⟩
/-- Rotation entry 4030 in the panel certificates modulo 241. -/
noncomputable def e241x4030 : Entry :=
  ⟨((-2690,1730,-1685),(2165,610,-2830),(1070,3115,1490)),3,0,218⟩
/-- Rotation entry 4031 in the panel certificates modulo 241. -/
noncomputable def e241x4031 : Entry := ⟨((-1428,0,3321),(0,-3615,0),(-3321,0,-1428)),0,2,3⟩
/-- Rotation entry 4032 in the panel certificates modulo 241. -/
noncomputable def e241x4032 : Entry := ⟨((-1260,540,3345),(3324,-495,1332),(657,3540,-324)),0,2,11⟩
/-- Rotation entry 4033 in the panel certificates modulo 241. -/
noncomputable def e241x4033 : Entry := ⟨((3135,1440,1080),(504,1380,-3303),(-1728,3015,996)),0,2,56⟩
/-- Rotation entry 4034 in the panel certificates modulo 241. -/
noncomputable def e241x4034 : Entry :=
  ⟨((1617,1980,2556),(3060,-1860,-495),(1044,2385,-2508)),0,2,87⟩
/-- Rotation entry 4035 in the panel certificates modulo 241. -/
noncomputable def e241x4035 : Entry :=
  ⟨((1380,2385,2340),(2961,300,-2052),(-1548,2700,-1839)),0,2,111⟩
/-- Rotation entry 4036 in the panel certificates modulo 241. -/
noncomputable def e241x4036 : Entry :=
  ⟨((-3015,540,-1920),(1692,2535,-1944),(-1056,2520,2367)),0,2,116⟩
/-- Rotation entry 4037 in the panel certificates modulo 241. -/
noncomputable def e241x4037 : Entry :=
  ⟨((657,2340,2676),(3276,-1455,468),(1380,2340,-2385)),0,2,118⟩
/-- Rotation entry 4038 in the panel certificates modulo 241. -/
noncomputable def e241x4038 : Entry :=
  ⟨((-3456,705,792),(-1017,-1440,-3156),(-300,-3240,1575)),0,2,130⟩
/-- Rotation entry 4039 in the panel certificates modulo 241. -/
noncomputable def e241x4039 : Entry := ⟨((-300,-1260,3375),(3537,540,516),(-684,3345,1188)),0,2,159⟩
/-- Rotation entry 4040 in the panel certificates modulo 241. -/
noncomputable def e241x4040 : Entry :=
  ⟨((1860,3015,-720),(2232,-720,2751),(-2151,1860,2232)),0,2,165⟩
/-- Rotation entry 4041 in the panel certificates modulo 241. -/
noncomputable def e241x4041 : Entry :=
  ⟨((-135,3060,1920),(1548,1785,-2736),(3264,-720,1377)),0,2,171⟩
/-- Rotation entry 4042 in the panel certificates modulo 241. -/
noncomputable def e241x4042 : Entry :=
  ⟨((-153,3240,1596),(-1860,-1440,2745),(3096,-705,1728)),0,2,184⟩
/-- Rotation entry 4043 in the panel certificates modulo 241. -/
noncomputable def e241x4043 : Entry := ⟨((-3528,720,321),(-729,-3540,-72),(-300,135,-3600)),0,2,195⟩
/-- Rotation entry 4044 in the panel certificates modulo 241. -/
noncomputable def e241x4044 : Entry :=
  ⟨((-2001,1980,-2268),(1332,-1860,-2799),(-2700,-2385,300)),0,2,205⟩
/-- Rotation entry 4045 in the panel certificates modulo 241. -/
noncomputable def e241x4045 : Entry :=
  ⟨((-1785,1260,-2880),(-2016,-3000,-63),(-2412,1575,2184)),0,2,216⟩
/-- Rotation entry 4046 in the panel certificates modulo 241. -/
noncomputable def e241x4046 : Entry :=
  ⟨((-2340,1455,2340),(-2385,468,-2676),(-1380,-3276,657)),0,5,46⟩
/-- Rotation entry 4047 in the panel certificates modulo 241. -/
noncomputable def e241x4047 : Entry :=
  ⟨((-1920,2529,-1728),(540,-1728,-3129),(3015,1920,-540)),0,5,138⟩
/-- Rotation entry 4048 in the panel certificates modulo 241. -/
noncomputable def e241x4048 : Entry :=
  ⟨((1575,2184,2412),(3000,63,-2016),(1260,-2880,1785)),0,5,231⟩
/-- Rotation entry 4049 in the panel certificates modulo 241. -/
noncomputable def e241x4049 : Entry := ⟨((-181,3550,-658),(1750,-490,-3125),(3158,475,1694)),3,2,14⟩
/-- Rotation entry 4050 in the panel certificates modulo 241. -/
noncomputable def e241x4050 : Entry :=
  ⟨((-2378,2645,646),(1870,2210,-2165),(-1979,-1090,-2822)),3,2,124⟩
/-- Rotation entry 4051 in the panel certificates modulo 241. -/
noncomputable def e241x4051 : Entry :=
  ⟨((-2198,2390,-1589),(-1114,-2555,-2302),(-2645,-910,2290)),3,2,210⟩
/-- Rotation entry 4052 in the panel certificates modulo 241. -/
noncomputable def e241x4052 : Entry :=
  ⟨((-490,1450,3275),(-2555,-2458,706),(-2510,2219,-1358)),3,5,41⟩
/-- Rotation entry 4053 in the panel certificates modulo 241. -/
noncomputable def e241x4053 : Entry :=
  ⟨((540,3345,1260),(-2520,1260,-2265),(-2535,-540,2520)),0,0,41⟩
/-- Rotation entry 4054 in the panel certificates modulo 241. -/
noncomputable def e241x4054 : Entry :=
  ⟨((-1835,2690,1570),(-1730,635,-3110),(2590,2330,-965)),3,0,29⟩
/-- Rotation entry 4055 in the panel certificates modulo 241. -/
noncomputable def e241x4055 : Entry :=
  ⟨((635,-1730,3110),(-2330,-2590,-965),(-2690,1835,1570)),3,0,53⟩
/-- Rotation entry 4056 in the panel certificates modulo 241. -/
noncomputable def e241x4056 : Entry :=
  ⟨((-3290,-430,1435),(-770,-2485,-2510),(1285,-2590,2170)),3,0,54⟩
/-- Rotation entry 4057 in the panel certificates modulo 241. -/
noncomputable def e241x4057 : Entry := ⟨((1450,3275,490),(-635,-250,3550),(-3250,1510,-475)),3,0,63⟩
/-- Rotation entry 4058 in the panel certificates modulo 241. -/
noncomputable def e241x4058 : Entry :=
  ⟨((-3115,1750,-550),(1750,2510,-1925),(550,1925,3010)),3,0,98⟩
/-- Rotation entry 4059 in the panel certificates modulo 241. -/
noncomputable def e241x4059 : Entry :=
  ⟨((-1925,2510,1750),(-3010,-1925,-550),(550,-1750,3115)),3,0,114⟩
/-- Rotation entry 4060 in the panel certificates modulo 241. -/
noncomputable def e241x4060 : Entry :=
  ⟨((-1310,3365,-170),(2870,1210,1835),(-1765,-530,3110)),3,0,127⟩
/-- Rotation entry 4061 in the panel certificates modulo 241. -/
noncomputable def e241x4061 : Entry :=
  ⟨((-2165,2630,1210),(-2470,-890,-2485),(1510,2315,-2330)),3,0,134⟩
/-- Rotation entry 4062 in the panel certificates modulo 241. -/
noncomputable def e241x4062 : Entry :=
  ⟨((1925,1750,2510),(3010,-550,-1925),(-550,3115,-1750)),3,0,145⟩
/-- Rotation entry 4063 in the panel certificates modulo 241. -/
noncomputable def e241x4063 : Entry :=
  ⟨((-2450,350,2635),(-875,-3490,-350),(-2510,875,-2450)),3,0,149⟩
/-- Rotation entry 4064 in the panel certificates modulo 241. -/
noncomputable def e241x4064 : Entry :=
  ⟨((-770,3290,1285),(2485,-430,2590),(2510,1435,-2170)),3,0,150⟩
/-- Rotation entry 4065 in the panel certificates modulo 241. -/
noncomputable def e241x4065 : Entry :=
  ⟨((-2990,-1150,1675),(650,-3365,-1150),(1925,-650,2990)),3,0,230⟩
/-- Rotation entry 4066 in the panel certificates modulo 241. -/
noncomputable def e241x4066 : Entry := ⟨((-2890,85,2170),(2165,-170,2890),(170,3610,85)),4,0,33⟩
/-- Rotation entry 4067 in the panel certificates modulo 241. -/
noncomputable def e241x4067 : Entry := ⟨((-2890,2170,85),(2165,2890,-170),(170,85,3610)),4,0,39⟩
/-- Rotation entry 4068 in the panel certificates modulo 241. -/
noncomputable def e241x4068 : Entry := ⟨((-3610,-5,190),(190,-190,3605),(5,3610,190)),4,0,44⟩
/-- Rotation entry 4069 in the panel certificates modulo 241. -/
noncomputable def e241x4069 : Entry :=
  ⟨((-635,1730,3110),(-2330,-2590,965),(2690,-1835,1570)),4,0,54⟩
/-- Rotation entry 4070 in the panel certificates modulo 241. -/
noncomputable def e241x4070 : Entry :=
  ⟨((-635,3110,1730),(-2330,965,-2590),(2690,1570,-1835)),4,0,56⟩
/-- Rotation entry 4071 in the panel certificates modulo 241. -/
noncomputable def e241x4071 : Entry :=
  ⟨((-3250,475,1510),(-1450,490,-3275),(-635,-3550,-250)),4,0,62⟩
/-- Rotation entry 4072 in the panel certificates modulo 241. -/
noncomputable def e241x4072 : Entry := ⟨((-2330,2690,635),(965,1570,-3110),(2590,1835,1730)),4,0,98⟩
/-- Rotation entry 4073 in the panel certificates modulo 241. -/
noncomputable def e241x4073 : Entry :=
  ⟨((-3310,1045,-1010),(-805,-3410,-890),(-1210,-590,3355)),4,0,105⟩
/-- Rotation entry 4074 in the panel certificates modulo 241. -/
noncomputable def e241x4074 : Entry :=
  ⟨((-3190,-1685,-230),(485,-1370,3310),(-1630,2890,1435)),4,0,127⟩
/-- Rotation entry 4075 in the panel certificates modulo 241. -/
noncomputable def e241x4075 : Entry :=
  ⟨((-3310,-1010,1045),(-805,-890,-3410),(-1210,3355,-590)),4,0,158⟩
/-- Rotation entry 4076 in the panel certificates modulo 241. -/
noncomputable def e241x4076 : Entry :=
  ⟨((-2330,635,2690),(965,-3110,1570),(2590,1730,1835)),4,0,165⟩
/-- Rotation entry 4077 in the panel certificates modulo 241. -/
noncomputable def e241x4077 : Entry :=
  ⟨((1150,1010,3275),(2885,-2150,-350),(1850,2725,-1490)),4,0,167⟩
/-- Rotation entry 4078 in the panel certificates modulo 241. -/
noncomputable def e241x4078 : Entry := ⟨((1930,2885,1010),(2990,-2030,85),(-635,-790,3470)),4,0,169⟩
/-- Rotation entry 4079 in the panel certificates modulo 241. -/
noncomputable def e241x4079 : Entry :=
  ⟨((-890,2690,-2245),(-1205,-2410,-2410),(-3290,155,1490)),4,0,195⟩
/-- Rotation entry 4080 in the panel certificates modulo 241. -/
noncomputable def e241x4080 : Entry :=
  ⟨((-790,1090,3355),(2590,-2155,1310),(-2395,-2690,310)),4,0,214⟩
/-- Rotation entry 4081 in the panel certificates modulo 241. -/
noncomputable def e241x4081 : Entry :=
  ⟨((-1730,1685,2690),(610,-2830,2165),(3115,1490,1070)),4,0,221⟩
/-- Rotation entry 4082 in the panel certificates modulo 241. -/
noncomputable def e241x4082 : Entry :=
  ⟨((-790,3355,1090),(2590,1310,-2155),(-2395,310,-2690)),4,0,231⟩
/-- Rotation entry 4083 in the panel certificates modulo 241. -/
noncomputable def e241x4083 : Entry :=
  ⟨((-2470,-2165,1510),(2485,-1210,2330),(-890,2630,2315)),4,0,240⟩
/-- Rotation entry 4084 in the panel certificates modulo 241. -/
noncomputable def e241x4084 : Entry := ⟨((-3324,495,-1332),(657,3540,-324),(-1260,540,3345)),0,2,11⟩
/-- Rotation entry 4085 in the panel certificates modulo 241. -/
noncomputable def e241x4085 : Entry :=
  ⟨((-2568,2520,351),(2340,2535,-1080),(-999,-540,-3432)),0,2,16⟩
/-- Rotation entry 4086 in the panel certificates modulo 241. -/
noncomputable def e241x4086 : Entry :=
  ⟨((-1980,3015,-240),(-2919,-1980,-792),(-792,-240,3519)),0,2,70⟩
/-- Rotation entry 4087 in the panel certificates modulo 241. -/
noncomputable def e241x4087 : Entry :=
  ⟨((1953,2520,1704),(3000,-1260,-1575),(-504,2265,-2772)),0,2,79⟩
/-- Rotation entry 4088 in the panel certificates modulo 241. -/
noncomputable def e241x4088 : Entry :=
  ⟨((495,1860,3060),(2556,1980,-1617),(2508,-2385,1044)),0,2,96⟩
/-- Rotation entry 4089 in the panel certificates modulo 241. -/
noncomputable def e241x4089 : Entry :=
  ⟨((-2808,1185,-1944),(1575,3240,-300),(-1644,1080,3033)),0,2,102⟩
/-- Rotation entry 4090 in the panel certificates modulo 241. -/
noncomputable def e241x4090 : Entry :=
  ⟨((-3519,-240,-792),(240,3015,-1980),(-792,1980,2919)),0,2,105⟩
/-- Rotation entry 4091 in the panel certificates modulo 241. -/
noncomputable def e241x4091 : Entry :=
  ⟨((-2913,720,2016),(-1440,1860,-2745),(-1584,-3015,-1212)),0,2,126⟩
/-- Rotation entry 4092 in the panel certificates modulo 241. -/
noncomputable def e241x4092 : Entry :=
  ⟨((-3375,1260,300),(-828,-1455,-3204),(996,3060,-1647)),0,2,129⟩
/-- Rotation entry 4093 in the panel certificates modulo 241. -/
noncomputable def e241x4093 : Entry :=
  ⟨((-1188,3345,-684),(516,-540,-3537),(-3375,-1260,-300)),0,2,132⟩
/-- Rotation entry 4094 in the panel certificates modulo 241. -/
noncomputable def e241x4094 : Entry := ⟨((-240,3015,1980),(3519,-240,792),(792,1980,-2919)),0,2,154⟩
/-- Rotation entry 4095 in the panel certificates modulo 241. -/
noncomputable def e241x4095 : Entry :=
  ⟨((-2745,2340,240),(624,1080,-3393),(-2268,-2535,-1224)),0,2,157⟩
/-- Rotation entry 4096 in the panel certificates modulo 241. -/
noncomputable def e241x4096 : Entry :=
  ⟨((2772,2265,-504),(1575,-1260,3000),(-1704,2520,1953)),0,2,161⟩
/-- Rotation entry 4097 in the panel certificates modulo 241. -/
noncomputable def e241x4097 : Entry :=
  ⟨((540,3015,1920),(-1728,1920,-2529),(-3129,-540,1728)),0,2,166⟩
/-- Rotation entry 4098 in the panel certificates modulo 241. -/
noncomputable def e241x4098 : Entry :=
  ⟨((-2556,1980,1617),(-2508,-2385,-1044),(-495,1860,-3060)),0,2,167⟩
/-- Rotation entry 4099 in the panel certificates modulo 241. -/
noncomputable def e241x4099 : Entry :=
  ⟨((-2751,-720,2232),(-720,-3015,-1860),(-2232,1860,-2151)),0,2,174⟩
/-- Rotation entry 4100 in the panel certificates modulo 241. -/
noncomputable def e241x4100 : Entry :=
  ⟨((-2385,2340,-1380),(2676,2340,-657),(-468,1455,3276)),0,2,180⟩
/-- Rotation entry 4101 in the panel certificates modulo 241. -/
noncomputable def e241x4101 : Entry :=
  ⟨((-1728,2700,1671),(-2079,-2400,1728),(-2400,135,-2700)),0,2,187⟩
/-- Rotation entry 4102 in the panel certificates modulo 241. -/
noncomputable def e241x4102 : Entry := ⟨((-288,3600,-159),(3591,300,288),(300,-135,-3600)),0,2,201⟩
/-- Rotation entry 4103 in the panel certificates modulo 241. -/
noncomputable def e241x4103 : Entry :=
  ⟨((-1881,3060,-408),(-3060,-1785,720),(-408,-720,-3519)),0,2,213⟩
/-- Rotation entry 4104 in the panel certificates modulo 241. -/
noncomputable def e241x4104 : Entry :=
  ⟨((1785,3060,-720),(-1548,135,-3264),(-2736,1920,1377)),0,2,222⟩
/-- Rotation entry 4105 in the panel certificates modulo 241. -/
noncomputable def e241x4105 : Entry :=
  ⟨((-1260,540,3345),(-3375,-516,-1188),(-300,3537,-684)),0,5,11⟩
/-- Rotation entry 4106 in the panel certificates modulo 241. -/
noncomputable def e241x4106 : Entry :=
  ⟨((-3240,-705,-1440),(300,-3456,1017),(-1575,792,3156)),0,5,25⟩
/-- Rotation entry 4107 in the panel certificates modulo 241. -/
noncomputable def e241x4107 : Entry :=
  ⟨((-1185,1080,3240),(3240,-729,1428),(-1080,-3372,729)),0,5,27⟩
/-- Rotation entry 4108 in the panel certificates modulo 241. -/
noncomputable def e241x4108 : Entry :=
  ⟨((-540,-1260,3345),(-495,-3324,-1332),(-3540,657,-324)),0,5,33⟩
/-- Rotation entry 4109 in the panel certificates modulo 241. -/
noncomputable def e241x4109 : Entry :=
  ⟨((-2535,540,2520),(-1080,-3432,-351),(-2340,999,-2568)),0,5,39⟩
/-- Rotation entry 4110 in the panel certificates modulo 241. -/
noncomputable def e241x4110 : Entry :=
  ⟨((-540,3432,-999),(-2535,-1080,-2340),(-2520,351,2568)),0,5,44⟩
/-- Rotation entry 4111 in the panel certificates modulo 241. -/
noncomputable def e241x4111 : Entry :=
  ⟨((-1440,705,3240),(-1860,-3096,-153),(-2745,1728,-1596)),0,5,56⟩
/-- Rotation entry 4112 in the panel certificates modulo 241. -/
noncomputable def e241x4112 : Entry :=
  ⟨((1440,2745,1860),(705,1728,-3096),(-3240,1596,153)),0,5,119⟩
/-- Rotation entry 4113 in the panel certificates modulo 241. -/
noncomputable def e241x4113 : Entry :=
  ⟨((-2880,63,2184),(1785,-2016,2412),(-1260,-3000,-1575)),0,5,129⟩
/-- Rotation entry 4114 in the panel certificates modulo 241. -/
noncomputable def e241x4114 : Entry :=
  ⟨((-2265,504,2772),(1260,-3000,1575),(2520,1953,1704)),0,5,134⟩
/-- Rotation entry 4115 in the panel certificates modulo 241. -/
noncomputable def e241x4115 : Entry :=
  ⟨((-3015,1860,-720),(1860,2151,-2232),(720,2232,2751)),0,5,145⟩
/-- Rotation entry 4116 in the panel certificates modulo 241. -/
noncomputable def e241x4116 : Entry := ⟨((1980,2919,792),(-240,-792,3519),(-3015,1980,240)),0,5,149⟩
/-- Rotation entry 4117 in the panel certificates modulo 241. -/
noncomputable def e241x4117 : Entry :=
  ⟨((1440,3312,-159),(3015,-1380,-1440),(1380,-441,3312)),0,5,150⟩
/-- Rotation entry 4118 in the panel certificates modulo 241. -/
noncomputable def e241x4118 : Entry :=
  ⟨((-2340,2676,-657),(1455,468,-3276),(2340,2385,1380)),0,5,158⟩
/-- Rotation entry 4119 in the panel certificates modulo 241. -/
noncomputable def e241x4119 : Entry := ⟨((-135,3600,300),(-300,288,-3591),(3600,159,-288)),0,5,187⟩
/-- Rotation entry 4120 in the panel certificates modulo 241. -/
noncomputable def e241x4120 : Entry :=
  ⟨((-2385,-300,2700),(-1380,-2961,-1548),(-2340,2052,-1839)),0,5,197⟩
/-- Rotation entry 4121 in the panel certificates modulo 241. -/
noncomputable def e241x4121 : Entry := ⟨((135,3600,-300),(-3540,72,-729),(-720,321,3528)),0,5,204⟩
/-- Rotation entry 4122 in the panel certificates modulo 241. -/
noncomputable def e241x4122 : Entry :=
  ⟨((-135,2700,-2400),(2700,1671,1728),(-2400,1728,2079)),0,5,207⟩
/-- Rotation entry 4123 in the panel certificates modulo 241. -/
noncomputable def e241x4123 : Entry :=
  ⟨((-135,1548,3264),(3060,1785,-720),(-1920,2736,-1377)),0,5,213⟩
/-- Rotation entry 4124 in the panel certificates modulo 241. -/
noncomputable def e241x4124 : Entry :=
  ⟨((135,3264,-1548),(-3060,-720,-1785),(-1920,1377,2736)),0,5,214⟩
/-- Rotation entry 4125 in the panel certificates modulo 241. -/
noncomputable def e241x4125 : Entry :=
  ⟨((-495,3156,-1692),(-3060,-1260,-1455),(-1860,1233,2844)),0,5,217⟩
/-- Rotation entry 4126 in the panel certificates modulo 241. -/
noncomputable def e241x4126 : Entry :=
  ⟨((-3375,-828,996),(300,-3204,-1647),(-1260,1455,-3060)),0,5,224⟩
/-- Rotation entry 4127 in the panel certificates modulo 241. -/
noncomputable def e241x4127 : Entry :=
  ⟨((-1260,3060,1455),(3375,996,828),(-300,-1647,3204)),0,5,225⟩
/-- Rotation entry 4128 in the panel certificates modulo 241. -/
noncomputable def e241x4128 : Entry :=
  ⟨((300,3204,1647),(3375,-828,996),(-1260,-1455,3060)),0,5,229⟩
/-- Rotation entry 4129 in the panel certificates modulo 241. -/
noncomputable def e241x4129 : Entry :=
  ⟨((-1860,-2385,1980),(3060,-1044,1617),(-495,2508,2556)),0,6,157⟩
/-- Rotation entry 4130 in the panel certificates modulo 241. -/
noncomputable def e241x4130 : Entry := ⟨((135,-300,3600),(-3540,-729,72),(-720,3528,321)),0,6,190⟩
/-- Rotation entry 4131 in the panel certificates modulo 241. -/
noncomputable def e241x4131 : Entry :=
  ⟨((-2385,2700,-300),(-1380,-1548,-2961),(-2340,-1839,2052)),0,6,201⟩
/-- Rotation entry 4132 in the panel certificates modulo 241. -/
noncomputable def e241x4132 : Entry :=
  ⟨((-1260,1455,3060),(3375,828,996),(-300,3204,-1647)),0,6,222⟩
/-- Rotation entry 4133 in the panel certificates modulo 241. -/
noncomputable def e241x4133 : Entry :=
  ⟨((-135,3264,1548),(3060,-720,1785),(-1920,-1377,2736)),0,6,233⟩
/-- Rotation entry 4134 in the panel certificates modulo 241. -/
noncomputable def e241x4134 : Entry :=
  ⟨((-890,3290,-1205),(805,-1018,-3374),(-3410,-1099,-482)),3,5,4⟩
/-- Rotation entry 4135 in the panel certificates modulo 241. -/
noncomputable def e241x4135 : Entry :=
  ⟨((-2155,2602,1286),(-2690,-1189,-2102),(-1090,-2210,2645)),3,5,169⟩
/-- Rotation entry 4136 in the panel certificates modulo 241. -/
noncomputable def e241x4136 : Entry :=
  ⟨((-2290,2302,-1589),(-910,-2555,-2390),(2645,1114,-2198)),4,5,139⟩
/-- Rotation entry 4137 in the panel certificates modulo 241. -/
noncomputable def e241x4137 : Entry := ⟨((3374,482,-1205),(-1205,2410,-2410),(482,2651,2410)),2,1,0⟩
/-- Rotation entry 4138 in the panel certificates modulo 241. -/
noncomputable def e241x4138 : Entry :=
  ⟨((-3374,482,-1205),(1205,2410,-2410),(-482,2651,2410)),3,4,0⟩
/-- Rotation entry 4139 in the panel certificates modulo 241. -/
noncomputable def e241x4139 : Entry :=
  ⟨((3240,1080,1185),(705,1440,-3240),(-1440,3135,1080)),0,0,20⟩
/-- Rotation entry 4140 in the panel certificates modulo 241. -/
noncomputable def e241x4140 : Entry := ⟨((540,-2535,2520),(-3345,540,1260),(1260,2520,2265)),0,0,59⟩
/-- Rotation entry 4141 in the panel certificates modulo 241. -/
noncomputable def e241x4141 : Entry :=
  ⟨((3000,1260,-1575),(1260,-3375,-300),(1575,300,3240)),0,0,100⟩
/-- Rotation entry 4142 in the panel certificates modulo 241. -/
noncomputable def e241x4142 : Entry := ⟨((3610,190,-5),(-190,3605,-190),(-5,190,3610)),1,0,35⟩
/-- Rotation entry 4143 in the panel certificates modulo 241. -/
noncomputable def e241x4143 : Entry := ⟨((3250,1510,475),(1450,-3275,490),(635,-250,-3550)),1,0,57⟩
/-- Rotation entry 4144 in the panel certificates modulo 241. -/
noncomputable def e241x4144 : Entry :=
  ⟨((-1150,3275,1010),(-2885,-350,-2150),(-1850,-1490,2725)),1,0,92⟩
/-- Rotation entry 4145 in the panel certificates modulo 241. -/
noncomputable def e241x4145 : Entry := ⟨((-1930,1010,2885),(-2990,85,-2030),(635,3470,-790)),1,0,94⟩
/-- Rotation entry 4146 in the panel certificates modulo 241. -/
noncomputable def e241x4146 : Entry :=
  ⟨((1630,1435,2890),(-3190,230,1685),(-485,3310,-1370)),1,0,128⟩
/-- Rotation entry 4147 in the panel certificates modulo 241. -/
noncomputable def e241x4147 : Entry :=
  ⟨((890,-2245,2690),(1205,-2410,-2410),(3290,1490,155)),1,0,199⟩
/-- Rotation entry 4148 in the panel certificates modulo 241. -/
noncomputable def e241x4148 : Entry :=
  ⟨((1730,2690,1685),(-610,2165,-2830),(-3115,1070,1490)),1,0,226⟩
/-- Rotation entry 4149 in the panel certificates modulo 241. -/
noncomputable def e241x4149 : Entry :=
  ⟨((2470,1510,-2165),(-2485,2330,-1210),(890,2315,2630)),1,0,237⟩
/-- Rotation entry 4150 in the panel certificates modulo 241. -/
noncomputable def e241x4150 : Entry :=
  ⟨((3290,1435,-430),(770,-2510,-2485),(-1285,2170,-2590)),3,0,49⟩
/-- Rotation entry 4151 in the panel certificates modulo 241. -/
noncomputable def e241x4151 : Entry :=
  ⟨((-1595,590,3190),(1210,-3190,1195),(3010,1595,1210)),3,0,58⟩
/-- Rotation entry 4152 in the panel certificates modulo 241. -/
noncomputable def e241x4152 : Entry := ⟨((-1450,490,3275),(-635,-3550,250),(3250,-475,1510)),3,0,61⟩
/-- Rotation entry 4153 in the panel certificates modulo 241. -/
noncomputable def e241x4153 : Entry :=
  ⟨((770,1285,3290),(-2485,2590,-430),(-2510,-2170,1435)),3,0,120⟩
/-- Rotation entry 4154 in the panel certificates modulo 241. -/
noncomputable def e241x4154 : Entry :=
  ⟨((1310,-170,3365),(-2870,1835,1210),(1765,3110,-530)),3,0,128⟩
/-- Rotation entry 4155 in the panel certificates modulo 241. -/
noncomputable def e241x4155 : Entry :=
  ⟨((2165,1210,2630),(2470,-2485,-890),(-1510,-2330,2315)),3,0,133⟩
/-- Rotation entry 4156 in the panel certificates modulo 241. -/
noncomputable def e241x4156 : Entry :=
  ⟨((3115,-550,1750),(-1750,-1925,2510),(-550,3010,1925)),3,0,168⟩
/-- Rotation entry 4157 in the panel certificates modulo 241. -/
noncomputable def e241x4157 : Entry := ⟨((2510,490,2555),(-245,-3490,910),(-2590,805,2390)),3,0,191⟩
/-- Rotation entry 4158 in the panel certificates modulo 241. -/
noncomputable def e241x4158 : Entry := ⟨((3490,245,910),(805,-2590,-2390),(490,2510,-2555)),3,0,200⟩
/-- Rotation entry 4159 in the panel certificates modulo 241. -/
noncomputable def e241x4159 : Entry :=
  ⟨((2410,1205,2410),(-155,3290,-1490),(2690,-890,-2245)),3,0,208⟩
/-- Rotation entry 4160 in the panel certificates modulo 241. -/
noncomputable def e241x4160 : Entry :=
  ⟨((2990,1675,-1150),(-650,-1150,-3365),(-1925,2990,-650)),3,0,220⟩
/-- Rotation entry 4161 in the panel certificates modulo 241. -/
noncomputable def e241x4161 : Entry :=
  ⟨((2690,-1685,1730),(-2165,-2830,610),(-1070,1490,3115)),3,0,229⟩
/-- Rotation entry 4162 in the panel certificates modulo 241. -/
noncomputable def e241x4162 : Entry :=
  ⟨((2170,1190,2635),(2635,-2170,-1190),(-1190,-2635,2170)),3,0,237⟩
/-- Rotation entry 4163 in the panel certificates modulo 241. -/
noncomputable def e241x4163 : Entry := ⟨((1428,3321,0),(0,0,-3615),(3321,-1428,0)),0,4,1⟩
/-- Rotation entry 4164 in the panel certificates modulo 241. -/
noncomputable def e241x4164 : Entry := ⟨((1260,3345,540),(-3324,1332,-495),(-657,-324,3540)),0,4,9⟩
/-- Rotation entry 4165 in the panel certificates modulo 241. -/
noncomputable def e241x4165 : Entry :=
  ⟨((2568,351,2520),(-2340,-1080,2535),(999,-3432,-540)),0,4,13⟩
/-- Rotation entry 4166 in the panel certificates modulo 241. -/
noncomputable def e241x4166 : Entry := ⟨((3276,657,-1380),(1455,-2340,2340),(468,2676,2385)),0,4,15⟩
/-- Rotation entry 4167 in the panel certificates modulo 241. -/
noncomputable def e241x4167 : Entry := ⟨((57,324,3600),(-3024,-1968,225),(1980,-3015,240)),0,4,70⟩
/-- Rotation entry 4168 in the panel certificates modulo 241. -/
noncomputable def e241x4168 : Entry :=
  ⟨((2385,-1380,2340),(-2676,-657,2340),(468,3276,1455)),0,4,71⟩
/-- Rotation entry 4169 in the panel certificates modulo 241. -/
noncomputable def e241x4169 : Entry :=
  ⟨((2808,-1944,1185),(-1575,-300,3240),(1644,3033,1080)),0,4,78⟩
/-- Rotation entry 4170 in the panel certificates modulo 241. -/
noncomputable def e241x4170 : Entry := ⟨((300,3375,-1260),(3537,-516,-540),(684,1188,3345)),0,4,80⟩
/-- Rotation entry 4171 in the panel certificates modulo 241. -/
noncomputable def e241x4171 : Entry :=
  ⟨((-2772,-504,2265),(-1575,3000,-1260),(1704,1953,2520)),0,4,81⟩
/-- Rotation entry 4172 in the panel certificates modulo 241. -/
noncomputable def e241x4172 : Entry :=
  ⟨((135,1920,3060),(-1548,-2736,1785),(-3264,1377,-720)),0,4,85⟩
/-- Rotation entry 4173 in the panel certificates modulo 241. -/
noncomputable def e241x4173 : Entry :=
  ⟨((2751,2232,-720),(720,-1860,-3015),(2232,-2151,1860)),0,4,89⟩
/-- Rotation entry 4174 in the panel certificates modulo 241. -/
noncomputable def e241x4174 : Entry :=
  ⟨((-1860,-720,3015),(-2232,2751,-720),(2151,2232,1860)),0,4,91⟩
/-- Rotation entry 4175 in the panel certificates modulo 241. -/
noncomputable def e241x4175 : Entry :=
  ⟨((2556,1617,1980),(2508,-1044,-2385),(495,-3060,1860)),0,4,92⟩
/-- Rotation entry 4176 in the panel certificates modulo 241. -/
noncomputable def e241x4176 : Entry :=
  ⟨((-540,1920,3015),(1728,-2529,1920),(3129,1728,-540)),0,4,97⟩
/-- Rotation entry 4177 in the panel certificates modulo 241. -/
noncomputable def e241x4177 : Entry :=
  ⟨((-1953,1704,2520),(-3000,-1575,-1260),(504,-2772,2265)),0,4,99⟩
/-- Rotation entry 4178 in the panel certificates modulo 241. -/
noncomputable def e241x4178 : Entry :=
  ⟨((2745,240,2340),(-624,-3393,1080),(2268,-1224,-2535)),0,4,106⟩
/-- Rotation entry 4179 in the panel certificates modulo 241. -/
noncomputable def e241x4179 : Entry :=
  ⟨((240,1980,3015),(-3519,792,-240),(-792,-2919,1980)),0,4,109⟩
/-- Rotation entry 4180 in the panel certificates modulo 241. -/
noncomputable def e241x4180 : Entry :=
  ⟨((-1056,-2367,2520),(3015,-1920,-540),(1692,1944,2535)),0,4,113⟩
/-- Rotation entry 4181 in the panel certificates modulo 241. -/
noncomputable def e241x4181 : Entry :=
  ⟨((-300,-1575,3240),(-3456,-792,-705),(-1017,3156,1440)),0,4,129⟩
/-- Rotation entry 4182 in the panel certificates modulo 241. -/
noncomputable def e241x4182 : Entry :=
  ⟨((3375,300,1260),(828,-3204,-1455),(-996,-1647,3060)),0,4,130⟩
/-- Rotation entry 4183 in the panel certificates modulo 241. -/
noncomputable def e241x4183 : Entry :=
  ⟨((1188,-684,3345),(-516,-3537,-540),(3375,-300,-1260)),0,4,131⟩
/-- Rotation entry 4184 in the panel certificates modulo 241. -/
noncomputable def e241x4184 : Entry :=
  ⟨((3015,1380,1440),(996,-3303,1080),(-1728,504,3135)),0,4,135⟩
/-- Rotation entry 4185 in the panel certificates modulo 241. -/
noncomputable def e241x4185 : Entry :=
  ⟨((2913,2016,720),(1440,-2745,1860),(1584,-1212,-3015)),0,4,144⟩
/-- Rotation entry 4186 in the panel certificates modulo 241. -/
noncomputable def e241x4186 : Entry :=
  ⟨((3015,-1920,540),(-1692,-1944,2535),(1056,2367,2520)),0,4,147⟩
/-- Rotation entry 4187 in the panel certificates modulo 241. -/
noncomputable def e241x4187 : Entry :=
  ⟨((3519,-792,-240),(-240,-1980,3015),(792,2919,1980)),0,4,151⟩
/-- Rotation entry 4188 in the panel certificates modulo 241. -/
noncomputable def e241x4188 : Entry :=
  ⟨((-495,3060,1860),(-2556,-1617,1980),(-2508,1044,-2385)),0,4,170⟩
/-- Rotation entry 4189 in the panel certificates modulo 241. -/
noncomputable def e241x4189 : Entry :=
  ⟨((-1617,2556,1980),(-3060,-495,-1860),(-1044,-2508,2385)),0,4,172⟩
/-- Rotation entry 4190 in the panel certificates modulo 241. -/
noncomputable def e241x4190 : Entry := ⟨((1980,-240,3015),(-2919,792,1980),(792,3519,-240)),0,4,185⟩
/-- Rotation entry 4191 in the panel certificates modulo 241. -/
noncomputable def e241x4191 : Entry := ⟨((288,-159,3600),(-3591,288,300),(-300,-3600,-135)),0,4,196⟩
/-- Rotation entry 4192 in the panel certificates modulo 241. -/
noncomputable def e241x4192 : Entry := ⟨((3528,321,720),(729,-72,-3540),(300,-3600,135)),0,4,199⟩
/-- Rotation entry 4193 in the panel certificates modulo 241. -/
noncomputable def e241x4193 : Entry :=
  ⟨((1728,1671,2700),(2079,1728,-2400),(2400,-2700,135)),0,4,205⟩
/-- Rotation entry 4194 in the panel certificates modulo 241. -/
noncomputable def e241x4194 : Entry := ⟨((159,288,3600),(-288,-3591,300),(-3600,300,135)),0,4,206⟩
/-- Rotation entry 4195 in the panel certificates modulo 241. -/
noncomputable def e241x4195 : Entry :=
  ⟨((2079,-672,2880),(672,-3321,-1260),(-2880,-1260,1785)),0,4,215⟩
/-- Rotation entry 4196 in the panel certificates modulo 241. -/
noncomputable def e241x4196 : Entry :=
  ⟨((3060,-1455,1260),(-1647,-3204,300),(-996,828,3375)),0,4,221⟩
/-- Rotation entry 4197 in the panel certificates modulo 241. -/
noncomputable def e241x4197 : Entry :=
  ⟨((1785,-2880,1260),(2016,-63,-3000),(2412,2184,1575)),0,4,227⟩
/-- Rotation entry 4198 in the panel certificates modulo 241. -/
noncomputable def e241x4198 : Entry :=
  ⟨((-1785,-720,3060),(1548,-3264,135),(2736,1377,1920)),0,4,228⟩
/-- Rotation entry 4199 in the panel certificates modulo 241. -/
noncomputable def e241x4199 : Entry :=
  ⟨((1881,-408,3060),(3060,720,-1785),(408,-3519,-720)),0,4,232⟩
/-- Rotation entry 4200 in the panel certificates modulo 241. -/
noncomputable def e241x4200 : Entry :=
  ⟨((3240,1428,729),(1080,-729,-3372),(1185,-3240,1080)),0,5,26⟩
/-- Rotation entry 4201 in the panel certificates modulo 241. -/
noncomputable def e241x4201 : Entry :=
  ⟨((1860,1440,2745),(3015,-1584,-1212),(720,2913,-2016)),0,5,70⟩
/-- Rotation entry 4202 in the panel certificates modulo 241. -/
noncomputable def e241x4202 : Entry :=
  ⟨((2400,-2241,1512),(2700,2088,-1191),(-135,1920,3060)),0,5,88⟩
/-- Rotation entry 4203 in the panel certificates modulo 241. -/
noncomputable def e241x4203 : Entry := ⟨((3540,-135,720),(720,1296,-3297),(-135,3372,1296)),0,5,97⟩
/-- Rotation entry 4204 in the panel certificates modulo 241. -/
noncomputable def e241x4204 : Entry :=
  ⟨((495,-2508,2556),(-3060,1044,1617),(1860,2385,1980)),0,5,103⟩
/-- Rotation entry 4205 in the panel certificates modulo 241. -/
noncomputable def e241x4205 : Entry :=
  ⟨((1860,1980,-2385),(-3060,1617,-1044),(495,2556,2508)),0,5,106⟩
/-- Rotation entry 4206 in the panel certificates modulo 241. -/
noncomputable def e241x4206 : Entry :=
  ⟨((2880,2184,-63),(1785,-2412,-2016),(-1260,1575,-3000)),0,5,133⟩
/-- Rotation entry 4207 in the panel certificates modulo 241. -/
noncomputable def e241x4207 : Entry :=
  ⟨((1860,2151,-2232),(-3015,1860,-720),(720,2232,2751)),0,5,145⟩
/-- Rotation entry 4208 in the panel certificates modulo 241. -/
noncomputable def e241x4208 : Entry := ⟨((-300,3591,288),(3600,288,159),(-135,-300,3600)),0,5,191⟩
/-- Rotation entry 4209 in the panel certificates modulo 241. -/
noncomputable def e241x4209 : Entry :=
  ⟨((1860,-1332,2799),(1980,-2001,-2268),(-2385,-2700,300)),0,5,200⟩
/-- Rotation entry 4210 in the panel certificates modulo 241. -/
noncomputable def e241x4210 : Entry := ⟨((3060,408,-1881),(720,-3519,408),(1785,720,3060)),0,5,218⟩
/-- Rotation entry 4211 in the panel certificates modulo 241. -/
noncomputable def e241x4211 : Entry :=
  ⟨((1185,3240,1080),(-3240,1428,-729),(1080,729,-3372)),0,6,32⟩
/-- Rotation entry 4212 in the panel certificates modulo 241. -/
noncomputable def e241x4212 : Entry := ⟨((540,-999,3432),(2535,-2340,-1080),(2520,2568,351)),0,6,35⟩
/-- Rotation entry 4213 in the panel certificates modulo 241. -/
noncomputable def e241x4213 : Entry := ⟨((2340,2340,1455),(2385,-2676,468),(1380,657,-3276)),0,6,37⟩
/-- Rotation entry 4214 in the panel certificates modulo 241. -/
noncomputable def e241x4214 : Entry := ⟨((540,3345,-1260),(495,-1332,-3324),(3540,-324,657)),0,6,42⟩
/-- Rotation entry 4215 in the panel certificates modulo 241. -/
noncomputable def e241x4215 : Entry := ⟨((2535,2520,540),(1080,-351,-3432),(2340,-2568,999)),0,6,48⟩
/-- Rotation entry 4216 in the panel certificates modulo 241. -/
noncomputable def e241x4216 : Entry :=
  ⟨((1440,3240,705),(1860,-153,-3096),(-2745,1596,-1728)),0,6,51⟩
/-- Rotation entry 4217 in the panel certificates modulo 241. -/
noncomputable def e241x4217 : Entry :=
  ⟨((2340,-657,2676),(-1455,-3276,468),(-2340,1380,2385)),0,6,108⟩
/-- Rotation entry 4218 in the panel certificates modulo 241. -/
noncomputable def e241x4218 : Entry :=
  ⟨((1920,-1728,2529),(-540,-3129,-1728),(-3015,-540,1920)),0,6,121⟩
/-- Rotation entry 4219 in the panel certificates modulo 241. -/
noncomputable def e241x4219 : Entry :=
  ⟨((-1440,1860,2745),(-705,-3096,1728),(3240,153,1596)),0,6,136⟩
/-- Rotation entry 4220 in the panel certificates modulo 241. -/
noncomputable def e241x4220 : Entry :=
  ⟨((135,-2400,2700),(2700,-1728,-1671),(2400,2079,1728)),0,6,188⟩
/-- Rotation entry 4221 in the panel certificates modulo 241. -/
noncomputable def e241x4221 : Entry := ⟨((135,300,3600),(300,-3591,288),(-3600,-288,159)),0,6,205⟩
/-- Rotation entry 4222 in the panel certificates modulo 241. -/
noncomputable def e241x4222 : Entry :=
  ⟨((-1575,2412,2184),(-1260,1785,-2880),(-3000,-2016,63)),0,6,211⟩
/-- Rotation entry 4223 in the panel certificates modulo 241. -/
noncomputable def e241x4223 : Entry :=
  ⟨((-300,1647,3204),(-3375,996,-828),(1260,3060,-1455)),0,6,218⟩
/-- Rotation entry 4224 in the panel certificates modulo 241. -/
noncomputable def e241x4224 : Entry :=
  ⟨((3375,996,-828),(-300,-1647,-3204),(1260,-3060,1455)),0,6,219⟩
/-- Rotation entry 4225 in the panel certificates modulo 241. -/
noncomputable def e241x4225 : Entry :=
  ⟨((-135,-1548,3264),(3060,-1785,-720),(1920,2736,1377)),0,6,234⟩
/-- Rotation entry 4226 in the panel certificates modulo 241. -/
noncomputable def e241x4226 : Entry :=
  ⟨((-875,3466,538),(-3490,-805,-490),(-350,-638,3541)),1,5,113⟩
/-- Rotation entry 4227 in the panel certificates modulo 241. -/
noncomputable def e241x4227 : Entry :=
  ⟨((181,-658,3550),(-1750,-3125,-490),(-3158,1694,475)),3,4,14⟩
/-- Rotation entry 4228 in the panel certificates modulo 241. -/
noncomputable def e241x4228 : Entry :=
  ⟨((1870,2165,-2210),(1979,-2822,-1090),(2378,646,2645)),3,4,146⟩
/-- Rotation entry 4229 in the panel certificates modulo 241. -/
noncomputable def e241x4229 : Entry :=
  ⟨((1579,-2422,2170),(-3122,-454,1765),(910,2645,2290)),3,4,209⟩
/-- Rotation entry 4230 in the panel certificates modulo 241. -/
noncomputable def e241x4230 : Entry :=
  ⟨((890,-1205,3290),(-805,-3374,-1018),(3410,-482,-1099)),3,6,2⟩
/-- Rotation entry 4231 in the panel certificates modulo 241. -/
noncomputable def e241x4231 : Entry :=
  ⟨((2155,1286,2602),(2690,-2102,-1189),(1090,2645,-2210)),3,6,94⟩
/-- Rotation entry 4232 in the panel certificates modulo 241. -/
noncomputable def e241x4232 : Entry :=
  ⟨((1260,-2520,2265),(-540,-2535,-2520),(-3345,-540,1260)),0,0,61⟩
/-- Rotation entry 4233 in the panel certificates modulo 241. -/
noncomputable def e241x4233 : Entry := ⟨((3600,240,-225),(225,-3600,-240),(240,-225,3600)),0,0,235⟩
/-- Rotation entry 4234 in the panel certificates modulo 241. -/
noncomputable def e241x4234 : Entry :=
  ⟨((2330,-635,2690),(2590,1730,-1835),(-965,3110,1570)),3,0,95⟩
/-- Rotation entry 4235 in the panel certificates modulo 241. -/
noncomputable def e241x4235 : Entry := ⟨((2870,1765,1310),(1835,-3110,170),(1210,530,-3365)),3,0,96⟩
/-- Rotation entry 4236 in the panel certificates modulo 241. -/
noncomputable def e241x4236 : Entry :=
  ⟨((1490,2725,1850),(-3275,1010,1150),(-350,2150,-2885)),3,0,176⟩
/-- Rotation entry 4237 in the panel certificates modulo 241. -/
noncomputable def e241x4237 : Entry := ⟨((2590,2390,805),(-2510,2555,490),(-245,-910,3490)),3,0,204⟩
/-- Rotation entry 4238 in the panel certificates modulo 241. -/
noncomputable def e241x4238 : Entry :=
  ⟨((-2340,-1080,2535),(-2568,-351,-2520),(-999,3432,540)),0,4,13⟩
/-- Rotation entry 4239 in the panel certificates modulo 241. -/
noncomputable def e241x4239 : Entry :=
  ⟨((2535,-1080,2340),(-1224,-3393,-240),(-2268,624,2745)),0,4,38⟩
/-- Rotation entry 4240 in the panel certificates modulo 241. -/
noncomputable def e241x4240 : Entry :=
  ⟨((-3135,1080,1440),(-504,-3303,1380),(1728,996,3015)),0,4,51⟩
/-- Rotation entry 4241 in the panel certificates modulo 241. -/
noncomputable def e241x4241 : Entry :=
  ⟨((3135,-1080,1440),(-1728,-996,3015),(504,3303,1380)),0,4,52⟩
/-- Rotation entry 4242 in the panel certificates modulo 241. -/
noncomputable def e241x4242 : Entry :=
  ⟨((-729,-1428,3240),(-3372,-729,-1080),(1080,-3240,-1185)),0,4,55⟩
/-- Rotation entry 4243 in the panel certificates modulo 241. -/
noncomputable def e241x4243 : Entry :=
  ⟨((153,1596,3240),(1860,2745,-1440),(-3096,1728,-705)),0,4,74⟩
/-- Rotation entry 4244 in the panel certificates modulo 241. -/
noncomputable def e241x4244 : Entry :=
  ⟨((-1380,2340,2385),(-2961,-2052,300),(1548,-1839,2700)),0,4,141⟩
/-- Rotation entry 4245 in the panel certificates modulo 241. -/
noncomputable def e241x4245 : Entry :=
  ⟨((-657,2676,2340),(-3276,468,-1455),(-1380,-2385,2340)),0,4,149⟩
/-- Rotation entry 4246 in the panel certificates modulo 241. -/
noncomputable def e241x4246 : Entry :=
  ⟨((1575,3000,1260),(-2412,2016,-1785),(-2184,-63,2880)),0,4,159⟩
/-- Rotation entry 4247 in the panel certificates modulo 241. -/
noncomputable def e241x4247 : Entry :=
  ⟨((2001,-2268,1980),(-1332,-2799,-1860),(2700,300,-2385)),0,4,187⟩
/-- Rotation entry 4248 in the panel certificates modulo 241. -/
noncomputable def e241x4248 : Entry := ⟨((-321,3528,-720),(-3600,-300,135),(72,729,3540)),0,4,189⟩
/-- Rotation entry 4249 in the panel certificates modulo 241. -/
noncomputable def e241x4249 : Entry :=
  ⟨((-1377,2736,1920),(-3264,-1548,-135),(-720,1785,-3060)),0,4,220⟩
/-- Rotation entry 4250 in the panel certificates modulo 241. -/
noncomputable def e241x4250 : Entry :=
  ⟨((1785,-2736,1548),(3060,1920,-135),(-720,1377,3264)),0,6,94⟩
/-- Rotation entry 4251 in the panel certificates modulo 241. -/
noncomputable def e241x4251 : Entry :=
  ⟨((2378,646,2645),(-1870,-2165,2210),(1979,-2822,-1090)),3,4,146⟩
/-- Rotation entry 4252 in the panel certificates modulo 241. -/
noncomputable def e241x4252 : Entry :=
  ⟨((2198,-1589,2390),(1114,-2302,-2555),(2645,2290,-910)),3,4,192⟩
/-- Rotation entry 4253 in the panel certificates modulo 241. -/
noncomputable def e241x4253 : Entry := ⟨((490,3275,1450),(2555,706,-2458),(2510,-1358,2219)),3,6,47⟩
/-- Rotation entry 4254 in the panel certificates modulo 241. -/
noncomputable def e241x4254 : Entry :=
  ⟨((2880,-1260,1785),(1260,-1455,-3060),(1785,3060,-720)),0,0,222⟩
/-- Rotation entry 4255 in the panel certificates modulo 241. -/
noncomputable def e241x4255 : Entry :=
  ⟨((2410,2690,-155),(-1205,890,-3290),(-2410,2245,1490)),3,0,66⟩
/-- Rotation entry 4256 in the panel certificates modulo 241. -/
noncomputable def e241x4256 : Entry := ⟨((530,1765,3110),(1210,2870,-1835),(3365,-1310,170)),3,0,78⟩
/-- Rotation entry 4257 in the panel certificates modulo 241. -/
noncomputable def e241x4257 : Entry :=
  ⟨((-3310,-485,1370),(-230,-3190,-1685),(1435,-1630,2890)),3,0,80⟩
/-- Rotation entry 4258 in the panel certificates modulo 241. -/
noncomputable def e241x4258 : Entry :=
  ⟨((-790,-635,3470),(-2030,2990,85),(-2885,-1930,-1010)),3,0,84⟩
/-- Rotation entry 4259 in the panel certificates modulo 241. -/
noncomputable def e241x4259 : Entry := ⟨((1190,-155,3410),(3410,-110,-1195),(155,3610,110)),3,0,112⟩
/-- Rotation entry 4260 in the panel certificates modulo 241. -/
noncomputable def e241x4260 : Entry :=
  ⟨((3010,-715,1870),(715,-2770,-2210),(-1870,-2210,2165)),3,0,124⟩
/-- Rotation entry 4261 in the panel certificates modulo 241. -/
noncomputable def e241x4261 : Entry :=
  ⟨((530,1210,3365),(-3110,1835,-170),(-1765,-2870,1310)),3,0,139⟩
/-- Rotation entry 4262 in the panel certificates modulo 241. -/
noncomputable def e241x4262 : Entry := ⟨((-3610,-110,155),(155,-3410,1190),(110,1195,3410)),3,0,179⟩
/-- Rotation entry 4263 in the panel certificates modulo 241. -/
noncomputable def e241x4263 : Entry := ⟨((310,3470,-965),(-3530,485,610),(715,890,3430)),3,0,180⟩
/-- Rotation entry 4264 in the panel certificates modulo 241. -/
noncomputable def e241x4264 : Entry :=
  ⟨((-657,-324,3540),(3324,-1332,495),(-1260,-3345,-540)),0,4,9⟩
/-- Rotation entry 4265 in the panel certificates modulo 241. -/
noncomputable def e241x4265 : Entry :=
  ⟨((-3033,1644,1080),(-300,1575,-3240),(1944,2808,1185)),0,4,132⟩
/-- Rotation entry 4266 in the panel certificates modulo 241. -/
noncomputable def e241x4266 : Entry :=
  ⟨((2700,-300,2385),(1839,-2052,-2340),(-1548,-2961,1380)),0,4,194⟩
/-- Rotation entry 4267 in the panel certificates modulo 241. -/
noncomputable def e241x4267 : Entry := ⟨((-720,3060,1785),(408,1881,-3060),(3519,408,720)),0,4,216⟩
/-- Rotation entry 4268 in the panel certificates modulo 241. -/
noncomputable def e241x4268 : Entry :=
  ⟨((-2412,-2184,1575),(1785,-2880,-1260),(2016,-63,3000)),0,4,217⟩
/-- Rotation entry 4269 in the panel certificates modulo 241. -/
noncomputable def e241x4269 : Entry :=
  ⟨((1377,-2736,1920),(3264,1548,-135),(-720,1785,3060)),0,4,226⟩
/-- Rotation entry 4270 in the panel certificates modulo 241. -/
noncomputable def e241x4270 : Entry :=
  ⟨((2412,2184,1575),(2016,-63,-3000),(1785,-2880,1260)),0,4,227⟩
/-- Rotation entry 4271 in the panel certificates modulo 241. -/
noncomputable def e241x4271 : Entry :=
  ⟨((2385,468,2676),(1380,-3276,-657),(-2340,-1455,2340)),0,6,36⟩
/-- Rotation entry 4272 in the panel certificates modulo 241. -/
noncomputable def e241x4272 : Entry :=
  ⟨((1860,3060,495),(2385,-1044,-2508),(1980,-1617,2556)),0,6,147⟩
/-- Rotation entry 4273 in the panel certificates modulo 241. -/
noncomputable def e241x4273 : Entry :=
  ⟨((-495,2508,2556),(-3060,1044,-1617),(1860,2385,-1980)),0,6,157⟩
/-- Rotation entry 4274 in the panel certificates modulo 241. -/
noncomputable def e241x4274 : Entry := ⟨((-3550,250,635),(86,-3173,1730),(677,1714,3110)),3,4,47⟩
/-- Rotation entry 4275 in the panel certificates modulo 241. -/
noncomputable def e241x4275 : Entry := ⟨((3355,1310,310),(1346,-3278,-715),(-22,-779,3530)),3,4,187⟩
/-- Rotation entry 4276 in the panel certificates modulo 241. -/
noncomputable def e241x4276 : Entry :=
  ⟨((-2880,-1260,1785),(-1260,-1455,-3060),(-1785,3060,-720)),0,0,215⟩
/-- Rotation entry 4277 in the panel certificates modulo 241. -/
noncomputable def e241x4277 : Entry :=
  ⟨((-3600,240,-225),(-225,-3600,-240),(-240,-225,3600)),0,0,238⟩
/-- Rotation entry 4278 in the panel certificates modulo 241. -/
noncomputable def e241x4278 : Entry :=
  ⟨((-2410,2690,-155),(1205,890,-3290),(2410,2245,1490)),2,0,66⟩
/-- Rotation entry 4279 in the panel certificates modulo 241. -/
noncomputable def e241x4279 : Entry :=
  ⟨((3310,-485,1370),(230,-3190,-1685),(-1435,-1630,2890)),2,0,77⟩
/-- Rotation entry 4280 in the panel certificates modulo 241. -/
noncomputable def e241x4280 : Entry :=
  ⟨((-530,1765,3110),(-1210,2870,-1835),(-3365,-1310,170)),2,0,79⟩
/-- Rotation entry 4281 in the panel certificates modulo 241. -/
noncomputable def e241x4281 : Entry := ⟨((790,-635,3470),(2030,2990,85),(2885,-1930,-1010)),2,0,89⟩
/-- Rotation entry 4282 in the panel certificates modulo 241. -/
noncomputable def e241x4282 : Entry :=
  ⟨((-2330,-635,2690),(-2590,1730,-1835),(965,3110,1570)),2,0,94⟩
/-- Rotation entry 4283 in the panel certificates modulo 241. -/
noncomputable def e241x4283 : Entry :=
  ⟨((-3010,-715,1870),(-715,-2770,-2210),(1870,-2210,2165)),2,0,113⟩
/-- Rotation entry 4284 in the panel certificates modulo 241. -/
noncomputable def e241x4284 : Entry :=
  ⟨((-1190,-155,3410),(-3410,-110,-1195),(-155,3610,110)),2,0,125⟩
/-- Rotation entry 4285 in the panel certificates modulo 241. -/
noncomputable def e241x4285 : Entry :=
  ⟨((-530,1210,3365),(3110,1835,-170),(1765,-2870,1310)),2,0,146⟩
/-- Rotation entry 4286 in the panel certificates modulo 241. -/
noncomputable def e241x4286 : Entry := ⟨((-310,3470,-965),(3530,485,610),(-715,890,3430)),2,0,185⟩
/-- Rotation entry 4287 in the panel certificates modulo 241. -/
noncomputable def e241x4287 : Entry :=
  ⟨((3610,-110,155),(-155,-3410,1190),(-110,1195,3410)),2,0,186⟩
/-- Rotation entry 4288 in the panel certificates modulo 241. -/
noncomputable def e241x4288 : Entry :=
  ⟨((-2410,1205,2410),(155,3290,-1490),(-2690,-890,-2245)),2,0,205⟩
/-- Rotation entry 4289 in the panel certificates modulo 241. -/
noncomputable def e241x4289 : Entry := ⟨((657,-324,3540),(-3324,-1332,495),(1260,-3345,-540)),0,1,8⟩
/-- Rotation entry 4290 in the panel certificates modulo 241. -/
noncomputable def e241x4290 : Entry := ⟨((2340,-1080,2535),(2568,-351,-2520),(999,3432,540)),0,1,16⟩
/-- Rotation entry 4291 in the panel certificates modulo 241. -/
noncomputable def e241x4291 : Entry :=
  ⟨((-2535,-1080,2340),(1224,-3393,-240),(2268,624,2745)),0,1,43⟩
/-- Rotation entry 4292 in the panel certificates modulo 241. -/
noncomputable def e241x4292 : Entry :=
  ⟨((729,-1428,3240),(3372,-729,-1080),(-1080,-3240,-1185)),0,1,50⟩
/-- Rotation entry 4293 in the panel certificates modulo 241. -/
noncomputable def e241x4293 : Entry :=
  ⟨((-3135,-1080,1440),(1728,-996,3015),(-504,3303,1380)),0,1,53⟩
/-- Rotation entry 4294 in the panel certificates modulo 241. -/
noncomputable def e241x4294 : Entry := ⟨((-57,324,3600),(3024,-1968,225),(-1980,-3015,240)),0,1,71⟩
/-- Rotation entry 4295 in the panel certificates modulo 241. -/
noncomputable def e241x4295 : Entry :=
  ⟨((1056,-2367,2520),(-3015,-1920,-540),(-1692,1944,2535)),0,1,124⟩
/-- Rotation entry 4296 in the panel certificates modulo 241. -/
noncomputable def e241x4296 : Entry :=
  ⟨((3033,1644,1080),(300,1575,-3240),(-1944,2808,1185)),0,1,129⟩
/-- Rotation entry 4297 in the panel certificates modulo 241. -/
noncomputable def e241x4297 : Entry :=
  ⟨((300,-1575,3240),(3456,-792,-705),(1017,3156,1440)),0,1,132⟩
/-- Rotation entry 4298 in the panel certificates modulo 241. -/
noncomputable def e241x4298 : Entry :=
  ⟨((-3015,1380,1440),(-996,-3303,1080),(1728,504,3135)),0,1,150⟩
/-- Rotation entry 4299 in the panel certificates modulo 241. -/
noncomputable def e241x4299 : Entry :=
  ⟨((-1575,3000,1260),(2412,2016,-1785),(2184,-63,2880)),0,1,162⟩
/-- Rotation entry 4300 in the panel certificates modulo 241. -/
noncomputable def e241x4300 : Entry :=
  ⟨((-2700,-300,2385),(-1839,-2052,-2340),(1548,-2961,1380)),0,1,187⟩
/-- Rotation entry 4301 in the panel certificates modulo 241. -/
noncomputable def e241x4301 : Entry := ⟨((321,3528,-720),(3600,-300,135),(-72,729,3540)),0,1,192⟩
/-- Rotation entry 4302 in the panel certificates modulo 241. -/
noncomputable def e241x4302 : Entry := ⟨((-159,288,3600),(288,-3591,300),(3600,300,135)),0,1,207⟩
/-- Rotation entry 4303 in the panel certificates modulo 241. -/
noncomputable def e241x4303 : Entry :=
  ⟨((-3060,-1455,1260),(-1647,3204,-300),(996,828,3375)),0,1,216⟩
/-- Rotation entry 4304 in the panel certificates modulo 241. -/
noncomputable def e241x4304 : Entry :=
  ⟨((1377,2736,1920),(3264,-1548,-135),(720,1785,-3060)),0,1,217⟩
/-- Rotation entry 4305 in the panel certificates modulo 241. -/
noncomputable def e241x4305 : Entry :=
  ⟨((2412,-2184,1575),(-1785,-2880,-1260),(-2016,-63,3000)),0,1,220⟩
/-- Rotation entry 4306 in the panel certificates modulo 241. -/
noncomputable def e241x4306 : Entry := ⟨((720,3060,1785),(-408,1881,-3060),(-3519,408,720)),0,1,221⟩
/-- Rotation entry 4307 in the panel certificates modulo 241. -/
noncomputable def e241x4307 : Entry :=
  ⟨((-2079,-672,2880),(-672,-3321,-1260),(2880,-1260,1785)),0,1,222⟩
/-- Rotation entry 4308 in the panel certificates modulo 241. -/
noncomputable def e241x4308 : Entry :=
  ⟨((-2412,2184,1575),(-2016,-63,-3000),(-1785,-2880,1260)),0,1,226⟩
/-- Rotation entry 4309 in the panel certificates modulo 241. -/
noncomputable def e241x4309 : Entry :=
  ⟨((-1377,-2736,1920),(-3264,1548,-135),(720,1785,3060)),0,1,227⟩
/-- Rotation entry 4310 in the panel certificates modulo 241. -/
noncomputable def e241x4310 : Entry :=
  ⟨((-2385,468,2676),(-1380,-3276,-657),(2340,-1455,2340)),0,6,45⟩
/-- Rotation entry 4311 in the panel certificates modulo 241. -/
noncomputable def e241x4311 : Entry :=
  ⟨((-1785,-2736,1548),(-3060,1920,-135),(720,1377,3264)),0,6,95⟩
/-- Rotation entry 4312 in the panel certificates modulo 241. -/
noncomputable def e241x4312 : Entry :=
  ⟨((-1860,3060,495),(-2385,-1044,-2508),(-1980,-1617,2556)),0,6,138⟩
/-- Rotation entry 4313 in the panel certificates modulo 241. -/
noncomputable def e241x4313 : Entry :=
  ⟨((495,2508,2556),(3060,1044,-1617),(-1860,2385,-1980)),0,6,152⟩
/-- Rotation entry 4314 in the panel certificates modulo 241. -/
noncomputable def e241x4314 : Entry := ⟨((3550,250,635),(-86,-3173,1730),(-677,1714,3110)),2,1,34⟩
/-- Rotation entry 4315 in the panel certificates modulo 241. -/
noncomputable def e241x4315 : Entry :=
  ⟨((-3355,1310,310),(-1346,-3278,-715),(22,-779,3530)),2,1,194⟩
/-- Rotation entry 4316 in the panel certificates modulo 241. -/
noncomputable def e241x4316 : Entry :=
  ⟨((-1579,-2422,2170),(3122,-454,1765),(-910,2645,2290)),2,1,204⟩
/-- Rotation entry 4317 in the panel certificates modulo 241. -/
noncomputable def e241x4317 : Entry :=
  ⟨((-3240,1080,1185),(-705,1440,-3240),(1440,3135,1080)),0,0,21⟩
/-- Rotation entry 4318 in the panel certificates modulo 241. -/
noncomputable def e241x4318 : Entry :=
  ⟨((-1260,-2520,2265),(540,-2535,-2520),(3345,-540,1260)),0,0,60⟩
/-- Rotation entry 4319 in the panel certificates modulo 241. -/
noncomputable def e241x4319 : Entry :=
  ⟨((-540,-2535,2520),(3345,540,1260),(-1260,2520,2265)),0,0,62⟩
/-- Rotation entry 4320 in the panel certificates modulo 241. -/
noncomputable def e241x4320 : Entry :=
  ⟨((-3000,1260,-1575),(-1260,-3375,-300),(-1575,300,3240)),0,0,101⟩
/-- Rotation entry 4321 in the panel certificates modulo 241. -/
noncomputable def e241x4321 : Entry :=
  ⟨((1595,590,3190),(-1210,-3190,1195),(-3010,1595,1210)),2,0,63⟩
/-- Rotation entry 4322 in the panel certificates modulo 241. -/
noncomputable def e241x4322 : Entry :=
  ⟨((-2870,1765,1310),(-1835,-3110,170),(-1210,530,-3365)),2,0,93⟩
/-- Rotation entry 4323 in the panel certificates modulo 241. -/
noncomputable def e241x4323 : Entry :=
  ⟨((-1490,2725,1850),(3275,1010,1150),(350,2150,-2885)),2,0,173⟩
/-- Rotation entry 4324 in the panel certificates modulo 241. -/
noncomputable def e241x4324 : Entry :=
  ⟨((-3490,245,910),(-805,-2590,-2390),(-490,2510,-2555)),2,0,201⟩
/-- Rotation entry 4325 in the panel certificates modulo 241. -/
noncomputable def e241x4325 : Entry := ⟨((-2590,2390,805),(2510,2555,490),(245,-910,3490)),2,0,209⟩
/-- Rotation entry 4326 in the panel certificates modulo 241. -/
noncomputable def e241x4326 : Entry :=
  ⟨((-2690,-1685,1730),(2165,-2830,610),(1070,1490,3115)),2,0,224⟩
/-- Rotation entry 4327 in the panel certificates modulo 241. -/
noncomputable def e241x4327 : Entry := ⟨((-1428,3321,0),(0,0,-3615),(-3321,-1428,0)),0,1,4⟩
/-- Rotation entry 4328 in the panel certificates modulo 241. -/
noncomputable def e241x4328 : Entry := ⟨((-1260,3345,540),(3324,1332,-495),(657,-324,3540)),0,1,8⟩
/-- Rotation entry 4329 in the panel certificates modulo 241. -/
noncomputable def e241x4329 : Entry := ⟨((3135,1080,1440),(504,-3303,1380),(-1728,996,3015)),0,1,54⟩
/-- Rotation entry 4330 in the panel certificates modulo 241. -/
noncomputable def e241x4330 : Entry :=
  ⟨((-153,1596,3240),(-1860,2745,-1440),(3096,1728,-705)),0,1,67⟩
/-- Rotation entry 4331 in the panel certificates modulo 241. -/
noncomputable def e241x4331 : Entry := ⟨((-300,3375,-1260),(3537,516,540),(-684,1188,3345)),0,1,77⟩
/-- Rotation entry 4332 in the panel certificates modulo 241. -/
noncomputable def e241x4332 : Entry :=
  ⟨((-135,1920,3060),(1548,-2736,1785),(3264,1377,-720)),0,1,88⟩
/-- Rotation entry 4333 in the panel certificates modulo 241. -/
noncomputable def e241x4333 : Entry :=
  ⟨((1860,-720,3015),(2232,2751,-720),(-2151,2232,1860)),0,1,98⟩
/-- Rotation entry 4334 in the panel certificates modulo 241. -/
noncomputable def e241x4334 : Entry :=
  ⟨((657,2676,2340),(3276,468,-1455),(1380,-2385,2340)),0,1,136⟩
/-- Rotation entry 4335 in the panel certificates modulo 241. -/
noncomputable def e241x4335 : Entry :=
  ⟨((-3015,-1920,540),(1692,-1944,2535),(-1056,2367,2520)),0,1,138⟩
/-- Rotation entry 4336 in the panel certificates modulo 241. -/
noncomputable def e241x4336 : Entry :=
  ⟨((1380,2340,2385),(2961,-2052,300),(-1548,-1839,2700)),0,1,144⟩
/-- Rotation entry 4337 in the panel certificates modulo 241. -/
noncomputable def e241x4337 : Entry :=
  ⟨((1617,2556,1980),(3060,-495,-1860),(1044,-2508,2385)),0,1,177⟩
/-- Rotation entry 4338 in the panel certificates modulo 241. -/
noncomputable def e241x4338 : Entry :=
  ⟨((-2001,-2268,1980),(1332,-2799,-1860),(-2700,300,-2385)),0,1,194⟩
/-- Rotation entry 4339 in the panel certificates modulo 241. -/
noncomputable def e241x4339 : Entry := ⟨((-3528,321,720),(-729,-72,-3540),(-300,-3600,135)),0,1,202⟩
/-- Rotation entry 4340 in the panel certificates modulo 241. -/
noncomputable def e241x4340 : Entry :=
  ⟨((-1785,-2880,1260),(-2016,-63,-3000),(-2412,2184,1575)),0,1,226⟩
/-- Rotation entry 4341 in the panel certificates modulo 241. -/
noncomputable def e241x4341 : Entry :=
  ⟨((-2340,2340,1455),(-2385,-2676,468),(-1380,657,-3276)),0,6,44⟩
/-- Rotation entry 4342 in the panel certificates modulo 241. -/
noncomputable def e241x4342 : Entry :=
  ⟨((-1920,-1728,2529),(540,-3129,-1728),(3015,-540,1920)),0,6,116⟩
/-- Rotation entry 4343 in the panel certificates modulo 241. -/
noncomputable def e241x4343 : Entry :=
  ⟨((1575,2412,2184),(1260,1785,-2880),(3000,-2016,63)),0,6,214⟩
/-- Rotation entry 4344 in the panel certificates modulo 241. -/
noncomputable def e241x4344 : Entry := ⟨((-181,-658,3550),(1750,-3125,-490),(3158,1694,475)),2,1,15⟩
/-- Rotation entry 4345 in the panel certificates modulo 241. -/
noncomputable def e241x4345 : Entry :=
  ⟨((-2378,646,2645),(1870,-2165,2210),(-1979,-2822,-1090)),2,1,139⟩
/-- Rotation entry 4346 in the panel certificates modulo 241. -/
noncomputable def e241x4346 : Entry :=
  ⟨((-2198,-1589,2390),(-1114,-2302,-2555),(-2645,2290,-910)),2,1,189⟩
/-- Rotation entry 4347 in the panel certificates modulo 241. -/
noncomputable def e241x4347 : Entry :=
  ⟨((-490,3275,1450),(-2555,706,-2458),(-2510,-1358,2219)),2,6,34⟩
/-- Rotation entry 4348 in the panel certificates modulo 241. -/
noncomputable def e241x4348 : Entry :=
  ⟨((-3290,1435,-430),(-770,-2510,-2485),(1285,2170,-2590)),2,0,56⟩
/-- Rotation entry 4349 in the panel certificates modulo 241. -/
noncomputable def e241x4349 : Entry := ⟨((1450,490,3275),(-635,3550,-250),(-3250,-475,1510)),2,0,60⟩
/-- Rotation entry 4350 in the panel certificates modulo 241. -/
noncomputable def e241x4350 : Entry :=
  ⟨((-770,1285,3290),(2485,2590,-430),(2510,-2170,1435)),2,0,117⟩
/-- Rotation entry 4351 in the panel certificates modulo 241. -/
noncomputable def e241x4351 : Entry :=
  ⟨((-2165,1210,2630),(-2470,-2485,-890),(1510,-2330,2315)),2,0,128⟩
/-- Rotation entry 4352 in the panel certificates modulo 241. -/
noncomputable def e241x4352 : Entry :=
  ⟨((-1310,-170,3365),(2870,1835,1210),(-1765,3110,-530)),2,0,133⟩
/-- Rotation entry 4353 in the panel certificates modulo 241. -/
noncomputable def e241x4353 : Entry :=
  ⟨((-3115,-550,1750),(1750,-1925,2510),(550,3010,1925)),2,0,165⟩
/-- Rotation entry 4354 in the panel certificates modulo 241. -/
noncomputable def e241x4354 : Entry := ⟨((-2510,490,2555),(245,-3490,910),(2590,805,2390)),2,0,190⟩
/-- Rotation entry 4355 in the panel certificates modulo 241. -/
noncomputable def e241x4355 : Entry :=
  ⟨((-2990,1675,-1150),(650,-1150,-3365),(1925,2990,-650)),2,0,217⟩
/-- Rotation entry 4356 in the panel certificates modulo 241. -/
noncomputable def e241x4356 : Entry :=
  ⟨((-2170,1190,2635),(-2635,-2170,-1190),(1190,-2635,2170)),2,0,236⟩
/-- Rotation entry 4357 in the panel certificates modulo 241. -/
noncomputable def e241x4357 : Entry := ⟨((-3610,190,-5),(190,3605,-190),(5,190,3610)),4,0,46⟩
/-- Rotation entry 4358 in the panel certificates modulo 241. -/
noncomputable def e241x4358 : Entry :=
  ⟨((-3250,1510,475),(-1450,-3275,490),(-635,-250,-3550)),4,0,64⟩
/-- Rotation entry 4359 in the panel certificates modulo 241. -/
noncomputable def e241x4359 : Entry := ⟨((1930,1010,2885),(2990,85,-2030),(-635,3470,-790)),4,0,95⟩
/-- Rotation entry 4360 in the panel certificates modulo 241. -/
noncomputable def e241x4360 : Entry :=
  ⟨((1150,3275,1010),(2885,-350,-2150),(1850,-1490,2725)),4,0,97⟩
/-- Rotation entry 4361 in the panel certificates modulo 241. -/
noncomputable def e241x4361 : Entry :=
  ⟨((-1630,1435,2890),(3190,230,1685),(485,3310,-1370)),4,0,133⟩
/-- Rotation entry 4362 in the panel certificates modulo 241. -/
noncomputable def e241x4362 : Entry :=
  ⟨((-890,-2245,2690),(-1205,-2410,-2410),(-3290,1490,155)),4,0,202⟩
/-- Rotation entry 4363 in the panel certificates modulo 241. -/
noncomputable def e241x4363 : Entry :=
  ⟨((-1730,2690,1685),(610,2165,-2830),(3115,1070,1490)),4,0,227⟩
/-- Rotation entry 4364 in the panel certificates modulo 241. -/
noncomputable def e241x4364 : Entry :=
  ⟨((-2470,1510,-2165),(2485,2330,-1210),(-890,2315,2630)),4,0,236⟩
/-- Rotation entry 4365 in the panel certificates modulo 241. -/
noncomputable def e241x4365 : Entry :=
  ⟨((-2568,351,2520),(2340,-1080,2535),(-999,-3432,-540)),0,1,16⟩
/-- Rotation entry 4366 in the panel certificates modulo 241. -/
noncomputable def e241x4366 : Entry :=
  ⟨((-2385,-1380,2340),(2676,-657,2340),(-468,3276,1455)),0,1,70⟩
/-- Rotation entry 4367 in the panel certificates modulo 241. -/
noncomputable def e241x4367 : Entry :=
  ⟨((2772,-504,2265),(1575,3000,-1260),(-1704,1953,2520)),0,1,76⟩
/-- Rotation entry 4368 in the panel certificates modulo 241. -/
noncomputable def e241x4368 : Entry :=
  ⟨((-2808,-1944,1185),(1575,-300,3240),(-1644,3033,1080)),0,1,79⟩
/-- Rotation entry 4369 in the panel certificates modulo 241. -/
noncomputable def e241x4369 : Entry :=
  ⟨((-2751,2232,-720),(-720,-1860,-3015),(-2232,-2151,1860)),0,1,84⟩
/-- Rotation entry 4370 in the panel certificates modulo 241. -/
noncomputable def e241x4370 : Entry :=
  ⟨((540,1920,3015),(-1728,-2529,1920),(-3129,1728,-540)),0,1,92⟩
/-- Rotation entry 4371 in the panel certificates modulo 241. -/
noncomputable def e241x4371 : Entry :=
  ⟨((-2556,1617,1980),(-2508,-1044,-2385),(-495,-3060,1860)),0,1,97⟩
/-- Rotation entry 4372 in the panel certificates modulo 241. -/
noncomputable def e241x4372 : Entry :=
  ⟨((1953,1704,2520),(3000,-1575,-1260),(-504,-2772,2265)),0,1,102⟩
/-- Rotation entry 4373 in the panel certificates modulo 241. -/
noncomputable def e241x4373 : Entry := ⟨((-240,1980,3015),(3519,792,-240),(792,-2919,1980)),0,1,104⟩
/-- Rotation entry 4374 in the panel certificates modulo 241. -/
noncomputable def e241x4374 : Entry :=
  ⟨((-2745,240,2340),(624,-3393,1080),(-2268,-1224,-2535)),0,1,107⟩
/-- Rotation entry 4375 in the panel certificates modulo 241. -/
noncomputable def e241x4375 : Entry :=
  ⟨((-1188,-684,3345),(516,-3537,-540),(-3375,-300,-1260)),0,1,130⟩
/-- Rotation entry 4376 in the panel certificates modulo 241. -/
noncomputable def e241x4376 : Entry :=
  ⟨((-3375,300,1260),(-828,-3204,-1455),(996,-1647,3060)),0,1,131⟩
/-- Rotation entry 4377 in the panel certificates modulo 241. -/
noncomputable def e241x4377 : Entry :=
  ⟨((-2913,2016,720),(-1440,-2745,1860),(-1584,-1212,-3015)),0,1,141⟩
/-- Rotation entry 4378 in the panel certificates modulo 241. -/
noncomputable def e241x4378 : Entry :=
  ⟨((-3519,-792,-240),(240,-1980,3015),(-792,2919,1980)),0,1,158⟩
/-- Rotation entry 4379 in the panel certificates modulo 241. -/
noncomputable def e241x4379 : Entry :=
  ⟨((495,3060,1860),(2556,-1617,1980),(2508,1044,-2385)),0,1,163⟩
/-- Rotation entry 4380 in the panel certificates modulo 241. -/
noncomputable def e241x4380 : Entry :=
  ⟨((-1980,-240,3015),(-2919,-792,-1980),(-792,3519,-240)),0,1,180⟩
/-- Rotation entry 4381 in the panel certificates modulo 241. -/
noncomputable def e241x4381 : Entry := ⟨((-288,-159,3600),(3591,288,300),(300,-3600,-135)),0,1,197⟩
/-- Rotation entry 4382 in the panel certificates modulo 241. -/
noncomputable def e241x4382 : Entry :=
  ⟨((-1728,1671,2700),(-2079,1728,-2400),(-2400,-2700,135)),0,1,208⟩
/-- Rotation entry 4383 in the panel certificates modulo 241. -/
noncomputable def e241x4383 : Entry :=
  ⟨((1785,-720,3060),(-1548,-3264,135),(-2736,1377,1920)),0,1,225⟩
/-- Rotation entry 4384 in the panel certificates modulo 241. -/
noncomputable def e241x4384 : Entry :=
  ⟨((-1881,-408,3060),(-3060,720,-1785),(-408,-3519,-720)),0,1,233⟩
/-- Rotation entry 4385 in the panel certificates modulo 241. -/
noncomputable def e241x4385 : Entry :=
  ⟨((-3240,1428,729),(-1080,-729,-3372),(-1185,-3240,1080)),0,5,31⟩
/-- Rotation entry 4386 in the panel certificates modulo 241. -/
noncomputable def e241x4386 : Entry :=
  ⟨((-1860,1440,2745),(-3015,-1584,-1212),(-720,2913,-2016)),0,5,71⟩
/-- Rotation entry 4387 in the panel certificates modulo 241. -/
noncomputable def e241x4387 : Entry :=
  ⟨((-2400,-2241,1512),(-2700,2088,-1191),(135,1920,3060)),0,5,85⟩
/-- Rotation entry 4388 in the panel certificates modulo 241. -/
noncomputable def e241x4388 : Entry := ⟨((-3540,-135,720),(-720,1296,-3297),(135,3372,1296)),0,5,92⟩
/-- Rotation entry 4389 in the panel certificates modulo 241. -/
noncomputable def e241x4389 : Entry :=
  ⟨((-1860,1980,-2385),(3060,1617,-1044),(-495,2556,2508)),0,5,107⟩
/-- Rotation entry 4390 in the panel certificates modulo 241. -/
noncomputable def e241x4390 : Entry :=
  ⟨((-495,-2508,2556),(3060,1044,1617),(-1860,2385,1980)),0,5,110⟩
/-- Rotation entry 4391 in the panel certificates modulo 241. -/
noncomputable def e241x4391 : Entry :=
  ⟨((-2880,2184,-63),(-1785,-2412,-2016),(1260,1575,-3000)),0,5,128⟩
/-- Rotation entry 4392 in the panel certificates modulo 241. -/
noncomputable def e241x4392 : Entry :=
  ⟨((-1860,2151,-2232),(3015,1860,-720),(-720,2232,2751)),0,5,140⟩
/-- Rotation entry 4393 in the panel certificates modulo 241. -/
noncomputable def e241x4393 : Entry := ⟨((300,3591,288),(-3600,288,159),(135,-300,3600)),0,5,190⟩
/-- Rotation entry 4394 in the panel certificates modulo 241. -/
noncomputable def e241x4394 : Entry :=
  ⟨((-1860,-1332,2799),(-1980,-2001,-2268),(2385,-2700,300)),0,5,201⟩
/-- Rotation entry 4395 in the panel certificates modulo 241. -/
noncomputable def e241x4395 : Entry :=
  ⟨((-3060,408,-1881),(-720,-3519,408),(-1785,720,3060)),0,5,219⟩
/-- Rotation entry 4396 in the panel certificates modulo 241. -/
noncomputable def e241x4396 : Entry :=
  ⟨((-1185,3240,1080),(3240,1428,-729),(-1080,729,-3372)),0,6,25⟩
/-- Rotation entry 4397 in the panel certificates modulo 241. -/
noncomputable def e241x4397 : Entry :=
  ⟨((-2535,2520,540),(-1080,-351,-3432),(-2340,-2568,999)),0,6,33⟩
/-- Rotation entry 4398 in the panel certificates modulo 241. -/
noncomputable def e241x4398 : Entry :=
  ⟨((-540,3345,-1260),(-495,-1332,-3324),(-3540,-324,657)),0,6,39⟩
/-- Rotation entry 4399 in the panel certificates modulo 241. -/
noncomputable def e241x4399 : Entry :=
  ⟨((-540,-999,3432),(-2535,-2340,-1080),(-2520,2568,351)),0,6,46⟩
/-- Rotation entry 4400 in the panel certificates modulo 241. -/
noncomputable def e241x4400 : Entry :=
  ⟨((-1440,3240,705),(-1860,-153,-3096),(-2745,-1596,1728)),0,6,54⟩
/-- Rotation entry 4401 in the panel certificates modulo 241. -/
noncomputable def e241x4401 : Entry :=
  ⟨((-2340,-657,2676),(1455,-3276,468),(2340,1380,2385)),0,6,105⟩
/-- Rotation entry 4402 in the panel certificates modulo 241. -/
noncomputable def e241x4402 : Entry :=
  ⟨((1440,1860,2745),(705,-3096,1728),(-3240,153,1596)),0,6,149⟩
/-- Rotation entry 4403 in the panel certificates modulo 241. -/
noncomputable def e241x4403 : Entry :=
  ⟨((-135,-2400,2700),(-2700,-1728,-1671),(-2400,2079,1728)),0,6,193⟩
/-- Rotation entry 4404 in the panel certificates modulo 241. -/
noncomputable def e241x4404 : Entry := ⟨((-135,300,3600),(-300,-3591,288),(3600,-288,159)),0,6,208⟩
/-- Rotation entry 4405 in the panel certificates modulo 241. -/
noncomputable def e241x4405 : Entry :=
  ⟨((-3375,996,-828),(300,-1647,-3204),(-1260,-3060,1455)),0,6,218⟩
/-- Rotation entry 4406 in the panel certificates modulo 241. -/
noncomputable def e241x4406 : Entry :=
  ⟨((300,1647,3204),(3375,996,-828),(-1260,3060,-1455)),0,6,219⟩
/-- Rotation entry 4407 in the panel certificates modulo 241. -/
noncomputable def e241x4407 : Entry :=
  ⟨((135,-1548,3264),(-3060,-1785,-720),(-1920,2736,1377)),0,6,231⟩
/-- Rotation entry 4408 in the panel certificates modulo 241. -/
noncomputable def e241x4408 : Entry :=
  ⟨((-1870,2165,-2210),(-1979,-2822,-1090),(-2378,646,2645)),2,1,139⟩
/-- Rotation entry 4409 in the panel certificates modulo 241. -/
noncomputable def e241x4409 : Entry :=
  ⟨((-890,-1205,3290),(805,-3374,-1018),(-3410,-482,-1099)),2,6,3⟩
/-- Rotation entry 4410 in the panel certificates modulo 241. -/
noncomputable def e241x4410 : Entry :=
  ⟨((-2155,1286,2602),(-2690,-2102,-1189),(-1090,2645,-2210)),2,6,95⟩
/-- Rotation entry 4411 in the panel certificates modulo 241. -/
noncomputable def e241x4411 : Entry := ⟨((875,3466,538),(3490,-805,-490),(350,-638,3541)),4,5,124⟩
/-- Rotation entry 4412 in the panel certificates modulo 241. -/
noncomputable def e241x4412 : Entry := ⟨((3374,-1205,482),(-1205,-2410,2410),(482,2410,2651)),3,2,0⟩
/-- Rotation entry 4413 in the panel certificates modulo 241. -/
noncomputable def e241x4413 : Entry :=
  ⟨((-3374,-1205,482),(1205,-2410,2410),(-482,2410,2651)),2,3,0⟩
/-- Rotation entry 4414 in the panel certificates modulo 241. -/
noncomputable def e241x4414 : Entry := ⟨((3615,0,0),(0,0,-3615),(0,-3615,0)),0,0,0⟩
/-- Rotation entry 4415 in the panel certificates modulo 241. -/
noncomputable def e241x4415 : Entry :=
  ⟨((2410,2410,-1205),(1205,-2410,-2410),(2410,-1205,2410)),1,0,0⟩
/-- Rotation entry 4416 in the panel certificates modulo 241. -/
noncomputable def e241x4416 : Entry :=
  ⟨((1205,-2410,2410),(-2410,1205,2410),(2410,2410,1205)),2,0,0⟩
/-- Rotation entry 4417 in the panel certificates modulo 241. -/
noncomputable def e241x4417 : Entry :=
  ⟨((2410,-2410,-1205),(1205,2410,-2410),(-2410,-1205,-2410)),3,0,0⟩
/-- Rotation entry 4418 in the panel certificates modulo 241. -/
noncomputable def e241x4418 : Entry := ⟨((2892,-2169,0),(0,0,3615),(-2169,-2892,0)),0,1,0⟩
/-- Rotation entry 4419 in the panel certificates modulo 241. -/
noncomputable def e241x4419 : Entry := ⟨((2169,0,2892),(0,3615,0),(2892,0,-2169)),0,2,0⟩
/-- Rotation entry 4420 in the panel certificates modulo 241. -/
noncomputable def e241x4420 : Entry := ⟨((2892,0,2169),(-2169,0,2892),(0,-3615,0)),0,3,0⟩
/-- Rotation entry 4421 in the panel certificates modulo 241. -/
noncomputable def e241x4421 : Entry := ⟨((2169,-2892,0),(-2892,-2169,0),(0,0,3615)),0,4,0⟩
/-- Rotation entry 4422 in the panel certificates modulo 241. -/
noncomputable def e241x4422 : Entry := ⟨((0,-2169,-2892),(0,2892,-2169),(3615,0,0)),0,5,0⟩
/-- Rotation entry 4423 in the panel certificates modulo 241. -/
noncomputable def e241x4423 : Entry := ⟨((2410,-2410,1205),(-1205,482,3374),(2410,2651,482)),4,6,0⟩
/-- Rotation entry 4424 in the panel certificates modulo 241. -/
noncomputable def e241x4424 : Entry :=
  ⟨((2410,482,-2651),(1205,-3374,482),(-2410,-1205,-2410)),3,6,0⟩
/-- Rotation entry 4425 in the panel certificates modulo 241. -/
noncomputable def e241x4425 : Entry := ⟨((0,-3615,0),(-3615,0,0),(0,0,-3615)),0,0,0⟩
/-- Rotation entry 4426 in the panel certificates modulo 241. -/
noncomputable def e241x4426 : Entry :=
  ⟨((2410,2410,-1205),(-1205,2410,2410),(2410,-1205,2410)),1,0,0⟩
/-- Rotation entry 4427 in the panel certificates modulo 241. -/
noncomputable def e241x4427 : Entry := ⟨((1205,3374,-482),(-2410,1205,2410),(2410,-482,2651)),2,6,0⟩
/-- Rotation entry 4428 in the panel certificates modulo 241. -/
noncomputable def e241x4428 : Entry := ⟨((0,2169,-2892),(-3615,0,0),(0,-2892,-2169)),0,6,0⟩
/-- Rotation entry 4429 in the panel certificates modulo 241. -/
noncomputable def e241x4429 : Entry := ⟨((0,0,-3615),(1800,-3135,0),(3135,1800,0)),0,0,1⟩
/-- Rotation entry 4430 in the panel certificates modulo 241. -/
noncomputable def e241x4430 : Entry := ⟨((1800,0,-3135),(-3135,0,-1800),(0,-3615,0)),0,0,2⟩
/-- Rotation entry 4431 in the panel certificates modulo 241. -/
noncomputable def e241x4431 : Entry := ⟨((3135,0,-1800),(1800,0,3135),(0,3615,0)),0,0,3⟩
/-- Rotation entry 4432 in the panel certificates modulo 241. -/
noncomputable def e241x4432 : Entry := ⟨((3135,-1800,0),(-1800,-3135,0),(0,0,-3615)),0,0,4⟩
/-- Rotation entry 4433 in the panel certificates modulo 241. -/
noncomputable def e241x4433 : Entry :=
  ⟨((1260,540,-3345),(-2265,-2520,-1260),(2520,-2535,540)),0,0,5⟩
/-- Rotation entry 4434 in the panel certificates modulo 241. -/
noncomputable def e241x4434 : Entry :=
  ⟨((2265,2520,-1260),(-2520,2535,540),(-1260,-540,-3345)),0,0,6⟩
/-- Rotation entry 4435 in the panel certificates modulo 241. -/
noncomputable def e241x4435 : Entry := ⟨((1260,-3345,540),(2265,1260,2520),(2520,540,-2535)),0,0,7⟩
/-- Rotation entry 4436 in the panel certificates modulo 241. -/
noncomputable def e241x4436 : Entry := ⟨((1260,-3345,-540),(2520,540,2535),(2265,1260,-2520)),0,0,8⟩
/-- Rotation entry 4437 in the panel certificates modulo 241. -/
noncomputable def e241x4437 : Entry :=
  ⟨((2265,-1260,2520),(-1260,-3345,-540),(2520,-540,-2535)),0,0,9⟩
/-- Rotation entry 4438 in the panel certificates modulo 241. -/
noncomputable def e241x4438 : Entry :=
  ⟨((2265,-1260,-2520),(-1260,-3345,540),(-2520,540,-2535)),0,0,10⟩
/-- Rotation entry 4439 in the panel certificates modulo 241. -/
noncomputable def e241x4439 : Entry :=
  ⟨((1260,-540,-3345),(-2265,2520,-1260),(-2520,-2535,-540)),0,0,11⟩
/-- Rotation entry 4440 in the panel certificates modulo 241. -/
noncomputable def e241x4440 : Entry :=
  ⟨((2520,2535,-540),(-2265,2520,1260),(1260,-540,3345)),0,0,12⟩
/-- Rotation entry 4441 in the panel certificates modulo 241. -/
noncomputable def e241x4441 : Entry :=
  ⟨((2340,2535,1080),(1455,-2340,2340),(2340,-1080,-2535)),0,0,15⟩
/-- Rotation entry 4442 in the panel certificates modulo 241. -/
noncomputable def e241x4442 : Entry :=
  ⟨((1455,-2340,-2340),(2340,-1080,2535),(2340,2535,-1080)),0,0,16⟩
/-- Rotation entry 4443 in the panel certificates modulo 241. -/
noncomputable def e241x4443 : Entry :=
  ⟨((1440,1080,-3135),(705,3240,1440),(3240,-1185,1080)),0,0,17⟩
/-- Rotation entry 4444 in the panel certificates modulo 241. -/
noncomputable def e241x4444 : Entry :=
  ⟨((3240,-1185,-1080),(-1440,-1080,-3135),(705,3240,-1440)),0,0,18⟩
/-- Rotation entry 4445 in the panel certificates modulo 241. -/
noncomputable def e241x4445 : Entry :=
  ⟨((3240,1080,-1185),(705,1440,3240),(1440,-3135,1080)),0,0,19⟩
/-- Rotation entry 4446 in the panel certificates modulo 241. -/
noncomputable def e241x4446 : Entry :=
  ⟨((3240,1080,1185),(-705,-1440,3240),(1440,-3135,-1080)),0,0,20⟩
/-- Rotation entry 4447 in the panel certificates modulo 241. -/
noncomputable def e241x4447 : Entry :=
  ⟨((705,-1440,3240),(1440,3135,1080),(3240,-1080,-1185)),0,0,21⟩
/-- Rotation entry 4448 in the panel certificates modulo 241. -/
noncomputable def e241x4448 : Entry :=
  ⟨((1440,3135,-1080),(-705,1440,3240),(3240,-1080,1185)),0,0,22⟩
/-- Rotation entry 4449 in the panel certificates modulo 241. -/
noncomputable def e241x4449 : Entry :=
  ⟨((705,-3240,1440),(-1440,1080,3135),(3240,1185,1080)),0,0,23⟩
/-- Rotation entry 4450 in the panel certificates modulo 241. -/
noncomputable def e241x4450 : Entry :=
  ⟨((705,-3240,-1440),(-3240,-1185,1080),(1440,-1080,3135)),0,0,24⟩
/-- Rotation entry 4451 in the panel certificates modulo 241. -/
noncomputable def e241x4451 : Entry :=
  ⟨((1080,1440,-3135),(-1185,3240,1080),(-3240,-705,-1440)),0,0,25⟩
/-- Rotation entry 4452 in the panel certificates modulo 241. -/
noncomputable def e241x4452 : Entry :=
  ⟨((3240,705,-1440),(1080,1440,3135),(1185,-3240,1080)),0,0,26⟩
/-- Rotation entry 4453 in the panel certificates modulo 241. -/
noncomputable def e241x4453 : Entry :=
  ⟨((1080,-3135,1440),(-3240,-1440,-705),(1185,-1080,-3240)),0,0,27⟩
/-- Rotation entry 4454 in the panel certificates modulo 241. -/
noncomputable def e241x4454 : Entry :=
  ⟨((1185,-1080,3240),(1080,-3135,-1440),(3240,1440,-705)),0,0,28⟩
/-- Rotation entry 4455 in the panel certificates modulo 241. -/
noncomputable def e241x4455 : Entry :=
  ⟨((-1080,-3135,-1440),(1185,1080,-3240),(3240,-1440,705)),0,0,29⟩
/-- Rotation entry 4456 in the panel certificates modulo 241. -/
noncomputable def e241x4456 : Entry :=
  ⟨((3240,-1440,-705),(-1185,-1080,-3240),(1080,3135,-1440)),0,0,30⟩
/-- Rotation entry 4457 in the panel certificates modulo 241. -/
noncomputable def e241x4457 : Entry :=
  ⟨((1185,3240,-1080),(3240,-705,1440),(1080,-1440,-3135)),0,0,31⟩
/-- Rotation entry 4458 in the panel certificates modulo 241. -/
noncomputable def e241x4458 : Entry :=
  ⟨((3240,-705,-1440),(1080,-1440,3135),(-1185,-3240,-1080)),0,0,32⟩
/-- Rotation entry 4459 in the panel certificates modulo 241. -/
noncomputable def e241x4459 : Entry :=
  ⟨((2535,-2520,-540),(-540,-1260,3345),(-2520,-2265,-1260)),0,0,33⟩
/-- Rotation entry 4460 in the panel certificates modulo 241. -/
noncomputable def e241x4460 : Entry :=
  ⟨((2535,-2520,540),(-540,-1260,-3345),(2520,2265,-1260)),0,0,34⟩
/-- Rotation entry 4461 in the panel certificates modulo 241. -/
noncomputable def e241x4461 : Entry :=
  ⟨((2535,-2340,-1080),(-2340,-1455,-2340),(1080,2340,-2535)),0,0,35⟩
/-- Rotation entry 4462 in the panel certificates modulo 241. -/
noncomputable def e241x4462 : Entry :=
  ⟨((2340,2340,1455),(-2535,1080,2340),(-1080,2535,-2340)),0,0,37⟩
/-- Rotation entry 4463 in the panel certificates modulo 241. -/
noncomputable def e241x4463 : Entry :=
  ⟨((2340,2340,-1455),(2535,-1080,2340),(1080,-2535,-2340)),0,0,38⟩
/-- Rotation entry 4464 in the panel certificates modulo 241. -/
noncomputable def e241x4464 : Entry :=
  ⟨((2535,-540,-2520),(-2520,-1260,-2265),(-540,3345,-1260)),0,0,39⟩
/-- Rotation entry 4465 in the panel certificates modulo 241. -/
noncomputable def e241x4465 : Entry :=
  ⟨((2535,-540,2520),(-2520,-1260,2265),(540,-3345,-1260)),0,0,40⟩
/-- Rotation entry 4466 in the panel certificates modulo 241. -/
noncomputable def e241x4466 : Entry :=
  ⟨((2520,-1260,2265),(540,3345,1260),(-2535,-540,2520)),0,0,41⟩
/-- Rotation entry 4467 in the panel certificates modulo 241. -/
noncomputable def e241x4467 : Entry :=
  ⟨((540,3345,-1260),(2535,540,2520),(2520,-1260,-2265)),0,0,42⟩
/-- Rotation entry 4468 in the panel certificates modulo 241. -/
noncomputable def e241x4468 : Entry :=
  ⟨((2535,2340,-1080),(-2340,1455,-2340),(-1080,2340,2535)),0,0,45⟩
/-- Rotation entry 4469 in the panel certificates modulo 241. -/
noncomputable def e241x4469 : Entry :=
  ⟨((2520,-2265,1260),(540,-1260,-3345),(2535,2520,-540)),0,0,47⟩
/-- Rotation entry 4470 in the panel certificates modulo 241. -/
noncomputable def e241x4470 : Entry :=
  ⟨((2520,-2265,-1260),(-2535,-2520,-540),(540,-1260,3345)),0,0,48⟩
/-- Rotation entry 4471 in the panel certificates modulo 241. -/
noncomputable def e241x4471 : Entry :=
  ⟨((3135,-1440,-1080),(-1080,-3240,1185),(1440,705,3240)),0,0,49⟩
/-- Rotation entry 4472 in the panel certificates modulo 241. -/
noncomputable def e241x4472 : Entry :=
  ⟨((3135,-1440,1080),(1080,3240,1185),(1440,705,-3240)),0,0,50⟩
/-- Rotation entry 4473 in the panel certificates modulo 241. -/
noncomputable def e241x4473 : Entry :=
  ⟨((3135,-1080,-1440),(-1080,1185,-3240),(-1440,-3240,-705)),0,0,51⟩
/-- Rotation entry 4474 in the panel certificates modulo 241. -/
noncomputable def e241x4474 : Entry :=
  ⟨((1080,-3240,-1185),(-3135,-1440,1080),(-1440,705,-3240)),0,0,55⟩
/-- Rotation entry 4475 in the panel certificates modulo 241. -/
noncomputable def e241x4475 : Entry :=
  ⟨((3345,-540,-1260),(1260,2520,2265),(-540,2535,-2520)),0,0,59⟩
/-- Rotation entry 4476 in the panel certificates modulo 241. -/
noncomputable def e241x4476 : Entry :=
  ⟨((3345,540,-1260),(-1260,2520,-2265),(540,2535,2520)),0,0,61⟩
/-- Rotation entry 4477 in the panel certificates modulo 241. -/
noncomputable def e241x4477 : Entry := ⟨((3345,540,1260),(540,2535,-2520),(-1260,2520,2265)),0,0,62⟩
/-- Rotation entry 4478 in the panel certificates modulo 241. -/
noncomputable def e241x4478 : Entry :=
  ⟨((1260,-2265,-2520),(540,-2520,2535),(3345,1260,540)),0,0,64⟩
/-- Rotation entry 4479 in the panel certificates modulo 241. -/
noncomputable def e241x4479 : Entry := ⟨((3615,0,0),(0,3135,-1800),(0,-1800,-3135)),0,0,66⟩
/-- Rotation entry 4480 in the panel certificates modulo 241. -/
noncomputable def e241x4480 : Entry :=
  ⟨((1980,-240,-3015),(2385,2340,1380),(1860,-2745,1440)),0,0,67⟩
/-- Rotation entry 4481 in the panel certificates modulo 241. -/
noncomputable def e241x4481 : Entry :=
  ⟨((2385,1860,-1980),(-2340,2745,-240),(1380,1440,3015)),0,0,68⟩
/-- Rotation entry 4482 in the panel certificates modulo 241. -/
noncomputable def e241x4482 : Entry :=
  ⟨((1380,-3015,1440),(2385,1980,1860),(2340,-240,-2745)),0,0,69⟩
/-- Rotation entry 4483 in the panel certificates modulo 241. -/
noncomputable def e241x4483 : Entry :=
  ⟨((1980,3015,-240),(-2385,1380,-2340),(-1860,1440,2745)),0,0,71⟩
/-- Rotation entry 4484 in the panel certificates modulo 241. -/
noncomputable def e241x4484 : Entry :=
  ⟨((2340,240,2745),(-2385,1980,1860),(1380,3015,-1440)),0,0,72⟩
/-- Rotation entry 4485 in the panel certificates modulo 241. -/
noncomputable def e241x4485 : Entry :=
  ⟨((2385,-1860,1980),(-2340,-2745,240),(-1380,1440,3015)),0,0,73⟩
/-- Rotation entry 4486 in the panel certificates modulo 241. -/
noncomputable def e241x4486 : Entry :=
  ⟨((1575,3240,300),(1260,-300,-3375),(3000,-1575,1260)),0,0,75⟩
/-- Rotation entry 4487 in the panel certificates modulo 241. -/
noncomputable def e241x4487 : Entry := ⟨((1575,3000,-1260),(300,1260,3375),(3240,-1575,300)),0,0,76⟩
/-- Rotation entry 4488 in the panel certificates modulo 241. -/
noncomputable def e241x4488 : Entry :=
  ⟨((3240,-300,-1575),(-1575,-1260,-3000),(300,-3375,1260)),0,0,77⟩
/-- Rotation entry 4489 in the panel certificates modulo 241. -/
noncomputable def e241x4489 : Entry :=
  ⟨((3000,-1260,-1575),(-1575,300,-3240),(-1260,-3375,300)),0,0,79⟩
/-- Rotation entry 4490 in the panel certificates modulo 241. -/
noncomputable def e241x4490 : Entry :=
  ⟨((3240,300,1575),(-300,-3375,1260),(1575,-1260,-3000)),0,0,80⟩
/-- Rotation entry 4491 in the panel certificates modulo 241. -/
noncomputable def e241x4491 : Entry :=
  ⟨((1575,-3000,1260),(-3240,-1575,300),(300,-1260,-3375)),0,0,81⟩
/-- Rotation entry 4492 in the panel certificates modulo 241. -/
noncomputable def e241x4492 : Entry :=
  ⟨((1575,-3240,-300),(-3000,-1575,1260),(-1260,-300,-3375)),0,0,82⟩
/-- Rotation entry 4493 in the panel certificates modulo 241. -/
noncomputable def e241x4493 : Entry := ⟨((1920,540,-3015),(135,3540,720),(3060,-495,1860)),0,0,83⟩
/-- Rotation entry 4494 in the panel certificates modulo 241. -/
noncomputable def e241x4494 : Entry := ⟨((3540,540,-495),(135,1920,3060),(720,-3015,1860)),0,0,85⟩
/-- Rotation entry 4495 in the panel certificates modulo 241. -/
noncomputable def e241x4495 : Entry :=
  ⟨((1920,-3015,-540),(-135,-720,3540),(-3060,-1860,-495)),0,0,86⟩
/-- Rotation entry 4496 in the panel certificates modulo 241. -/
noncomputable def e241x4496 : Entry := ⟨((1920,3015,540),(-3060,1860,495),(-135,720,-3540)),0,0,87⟩
/-- Rotation entry 4497 in the panel certificates modulo 241. -/
noncomputable def e241x4497 : Entry := ⟨((3540,495,540),(-135,3060,-1920),(-720,1860,3015)),0,0,89⟩
/-- Rotation entry 4498 in the panel certificates modulo 241. -/
noncomputable def e241x4498 : Entry := ⟨((3060,495,-1860),(-1920,540,-3015),(-135,3540,720)),0,0,90⟩
/-- Rotation entry 4499 in the panel certificates modulo 241. -/
noncomputable def e241x4499 : Entry :=
  ⟨((495,-3540,-540),(-3060,-135,-1920),(1860,720,-3015)),0,0,91⟩
/-- Rotation entry 4500 in the panel certificates modulo 241. -/
noncomputable def e241x4500 : Entry := ⟨((3540,135,-720),(540,1920,3015),(495,-3060,1860)),0,0,92⟩
/-- Rotation entry 4501 in the panel certificates modulo 241. -/
noncomputable def e241x4501 : Entry :=
  ⟨((3060,1920,-135),(-495,540,-3540),(1860,-3015,-720)),0,0,94⟩
/-- Rotation entry 4502 in the panel certificates modulo 241. -/
noncomputable def e241x4502 : Entry :=
  ⟨((3060,-1920,135),(-1860,-3015,-720),(-495,-540,3540)),0,0,95⟩
/-- Rotation entry 4503 in the panel certificates modulo 241. -/
noncomputable def e241x4503 : Entry := ⟨((3540,-135,720),(495,3060,-1860),(-540,1920,3015)),0,0,97⟩
/-- Rotation entry 4504 in the panel certificates modulo 241. -/
noncomputable def e241x4504 : Entry :=
  ⟨((3000,1575,1260),(-1575,3240,-300),(1260,300,-3375)),0,0,99⟩
/-- Rotation entry 4505 in the panel certificates modulo 241. -/
noncomputable def e241x4505 : Entry :=
  ⟨((1575,-300,-3240),(-3000,1260,-1575),(1260,3375,300)),0,0,101⟩
/-- Rotation entry 4506 in the panel certificates modulo 241. -/
noncomputable def e241x4506 : Entry :=
  ⟨((2745,-2340,240),(1860,2385,1980),(-1440,-1380,3015)),0,0,103⟩
/-- Rotation entry 4507 in the panel certificates modulo 241. -/
noncomputable def e241x4507 : Entry :=
  ⟨((2340,2385,-1380),(-240,1980,3015),(2745,-1860,1440)),0,0,104⟩
/-- Rotation entry 4508 in the panel certificates modulo 241. -/
noncomputable def e241x4508 : Entry :=
  ⟨((1440,-3015,-1380),(-1860,-1980,2385),(-2745,-240,-2340)),0,0,106⟩
/-- Rotation entry 4509 in the panel certificates modulo 241. -/
noncomputable def e241x4509 : Entry :=
  ⟨((2745,-240,-2340),(-1440,-3015,-1380),(-1860,1980,-2385)),0,0,107⟩
/-- Rotation entry 4510 in the panel certificates modulo 241. -/
noncomputable def e241x4510 : Entry :=
  ⟨((-240,3015,-1980),(2745,1440,1860),(2340,-1380,-2385)),0,0,108⟩
/-- Rotation entry 4511 in the panel certificates modulo 241. -/
noncomputable def e241x4511 : Entry :=
  ⟨((2340,-2385,1380),(240,1980,3015),(-2745,-1860,1440)),0,0,109⟩
/-- Rotation entry 4512 in the panel certificates modulo 241. -/
noncomputable def e241x4512 : Entry :=
  ⟨((2745,2340,-240),(1440,-1380,3015),(1860,-2385,-1980)),0,0,110⟩
/-- Rotation entry 4513 in the panel certificates modulo 241. -/
noncomputable def e241x4513 : Entry :=
  ⟨((1980,2385,-1860),(-240,2340,2745),(3015,-1380,1440)),0,0,112⟩
/-- Rotation entry 4514 in the panel certificates modulo 241. -/
noncomputable def e241x4514 : Entry := ⟨((1920,135,-3060),(540,3540,495),(3015,-720,1860)),0,0,114⟩
/-- Rotation entry 4515 in the panel certificates modulo 241. -/
noncomputable def e241x4515 : Entry :=
  ⟨((3015,-1860,-720),(-1920,-3060,-135),(540,-495,3540)),0,0,115⟩
/-- Rotation entry 4516 in the panel certificates modulo 241. -/
noncomputable def e241x4516 : Entry :=
  ⟨((3015,-540,1920),(720,3540,-135),(1860,-495,-3060)),0,0,116⟩
/-- Rotation entry 4517 in the panel certificates modulo 241. -/
noncomputable def e241x4517 : Entry :=
  ⟨((3015,240,1980),(-1380,-2340,2385),(1440,-2745,-1860)),0,0,118⟩
/-- Rotation entry 4518 in the panel certificates modulo 241. -/
noncomputable def e241x4518 : Entry :=
  ⟨((3015,-240,-1980),(-1440,-2745,-1860),(1380,-2340,2385)),0,0,119⟩
/-- Rotation entry 4519 in the panel certificates modulo 241. -/
noncomputable def e241x4519 : Entry :=
  ⟨((3015,1440,1380),(-240,2745,-2340),(-1980,1860,2385)),0,0,120⟩
/-- Rotation entry 4520 in the panel certificates modulo 241. -/
noncomputable def e241x4520 : Entry :=
  ⟨((1920,-135,3060),(-3015,-720,1860),(540,-3540,-495)),0,0,123⟩
/-- Rotation entry 4521 in the panel certificates modulo 241. -/
noncomputable def e241x4521 : Entry :=
  ⟨((720,-135,-3540),(-3015,-1920,-540),(1860,-3060,495)),0,0,124⟩
/-- Rotation entry 4522 in the panel certificates modulo 241. -/
noncomputable def e241x4522 : Entry :=
  ⟨((1380,-2385,-2340),(-3015,-1980,240),(1440,-1860,2745)),0,0,126⟩
/-- Rotation entry 4523 in the panel certificates modulo 241. -/
noncomputable def e241x4523 : Entry :=
  ⟨((1260,3000,-1575),(300,1575,3240),(3375,-1260,300)),0,0,127⟩
/-- Rotation entry 4524 in the panel certificates modulo 241. -/
noncomputable def e241x4524 : Entry :=
  ⟨((-1260,-1575,-3000),(300,-3240,1575),(3375,-300,-1260)),0,0,131⟩
/-- Rotation entry 4525 in the panel certificates modulo 241. -/
noncomputable def e241x4525 : Entry :=
  ⟨((3375,1260,300),(300,-1575,3240),(-1260,3000,1575)),0,0,132⟩
/-- Rotation entry 4526 in the panel certificates modulo 241. -/
noncomputable def e241x4526 : Entry :=
  ⟨((3375,300,-1260),(-1260,1575,-3000),(300,3240,1575)),0,0,133⟩
/-- Rotation entry 4527 in the panel certificates modulo 241. -/
noncomputable def e241x4527 : Entry :=
  ⟨((3375,1260,-300),(-300,1575,3240),(-1260,3000,-1575)),0,0,134⟩
/-- Rotation entry 4528 in the panel certificates modulo 241. -/
noncomputable def e241x4528 : Entry :=
  ⟨((1980,-2385,-1860),(240,2340,-2745),(3015,1380,1440)),0,0,135⟩
/-- Rotation entry 4529 in the panel certificates modulo 241. -/
noncomputable def e241x4529 : Entry :=
  ⟨((3015,1980,240),(1380,-2385,2340),(1440,-1860,-2745)),0,0,136⟩
/-- Rotation entry 4530 in the panel certificates modulo 241. -/
noncomputable def e241x4530 : Entry := ⟨((3015,720,1860),(-1920,135,3060),(-540,3540,-495)),0,0,137⟩
/-- Rotation entry 4531 in the panel certificates modulo 241. -/
noncomputable def e241x4531 : Entry := ⟨((3015,1920,-540),(-1860,3060,495),(720,-135,3540)),0,0,138⟩
/-- Rotation entry 4532 in the panel certificates modulo 241. -/
noncomputable def e241x4532 : Entry := ⟨((3015,540,1920),(-1860,-495,3060),(-720,3540,135)),0,0,139⟩
/-- Rotation entry 4533 in the panel certificates modulo 241. -/
noncomputable def e241x4533 : Entry :=
  ⟨((3015,1860,-720),(-540,-495,-3540),(1920,-3060,135)),0,0,140⟩
/-- Rotation entry 4534 in the panel certificates modulo 241. -/
noncomputable def e241x4534 : Entry :=
  ⟨((1440,2745,-1860),(3015,-240,1980),(1380,-2340,-2385)),0,0,141⟩
/-- Rotation entry 4535 in the panel certificates modulo 241. -/
noncomputable def e241x4535 : Entry :=
  ⟨((-240,-2745,-2340),(1980,1860,-2385),(3015,-1440,1380)),0,0,143⟩
/-- Rotation entry 4536 in the panel certificates modulo 241. -/
noncomputable def e241x4536 : Entry :=
  ⟨((540,-495,-3540),(-3015,1860,-720),(-1920,-3060,135)),0,0,145⟩
/-- Rotation entry 4537 in the panel certificates modulo 241. -/
noncomputable def e241x4537 : Entry :=
  ⟨((3015,-720,-1860),(-540,-3540,495),(-1920,-135,-3060)),0,0,148⟩
/-- Rotation entry 4538 in the panel certificates modulo 241. -/
noncomputable def e241x4538 : Entry :=
  ⟨((3015,-1980,-240),(1440,1860,2745),(1380,2385,-2340)),0,0,149⟩
/-- Rotation entry 4539 in the panel certificates modulo 241. -/
noncomputable def e241x4539 : Entry :=
  ⟨((3015,-1380,-1440),(240,-2340,2745),(-1980,-2385,-1860)),0,0,150⟩
/-- Rotation entry 4540 in the panel certificates modulo 241. -/
noncomputable def e241x4540 : Entry :=
  ⟨((2745,1860,1440),(-2340,2385,1380),(-240,-1980,3015)),0,0,151⟩
/-- Rotation entry 4541 in the panel certificates modulo 241. -/
noncomputable def e241x4541 : Entry :=
  ⟨((1860,-2385,1980),(1440,-1380,-3015),(2745,2340,240)),0,0,152⟩
/-- Rotation entry 4542 in the panel certificates modulo 241. -/
noncomputable def e241x4542 : Entry :=
  ⟨((1440,3015,-1380),(2745,-240,2340),(1860,-1980,-2385)),0,0,153⟩
/-- Rotation entry 4543 in the panel certificates modulo 241. -/
noncomputable def e241x4543 : Entry :=
  ⟨((2340,-1380,2385),(-2745,-1440,1860),(-240,3015,1980)),0,0,154⟩
/-- Rotation entry 4544 in the panel certificates modulo 241. -/
noncomputable def e241x4544 : Entry :=
  ⟨((2745,-1440,1860),(240,3015,1980),(2340,1380,-2385)),0,0,155⟩
/-- Rotation entry 4545 in the panel certificates modulo 241. -/
noncomputable def e241x4545 : Entry :=
  ⟨((2745,-2340,-240),(-1860,-2385,1980),(1440,1380,3015)),0,0,157⟩
/-- Rotation entry 4546 in the panel certificates modulo 241. -/
noncomputable def e241x4546 : Entry :=
  ⟨((300,3375,1260),(1575,-1260,3000),(3240,300,-1575)),0,0,161⟩
/-- Rotation entry 4547 in the panel certificates modulo 241. -/
noncomputable def e241x4547 : Entry :=
  ⟨((1575,-3000,-1260),(-300,1260,-3375),(-3240,-1575,-300)),0,0,162⟩
/-- Rotation entry 4548 in the panel certificates modulo 241. -/
noncomputable def e241x4548 : Entry :=
  ⟨((3540,-135,-720),(-540,1920,-3015),(-495,-3060,-1860)),0,0,163⟩
/-- Rotation entry 4549 in the panel certificates modulo 241. -/
noncomputable def e241x4549 : Entry := ⟨((3060,-135,1920),(495,3540,-540),(-1860,720,3015)),0,0,164⟩
/-- Rotation entry 4550 in the panel certificates modulo 241. -/
noncomputable def e241x4550 : Entry :=
  ⟨((-495,-540,-3540),(-1860,-3015,720),(3060,-1920,-135)),0,0,165⟩
/-- Rotation entry 4551 in the panel certificates modulo 241. -/
noncomputable def e241x4551 : Entry :=
  ⟨((-540,-3015,-1920),(-495,-1860,3060),(3540,-720,135)),0,0,166⟩
/-- Rotation entry 4552 in the panel certificates modulo 241. -/
noncomputable def e241x4552 : Entry :=
  ⟨((540,-3015,-1920),(-3540,-720,135),(-495,1860,-3060)),0,0,167⟩
/-- Rotation entry 4553 in the panel certificates modulo 241. -/
noncomputable def e241x4553 : Entry := ⟨((1860,720,3015),(495,-3540,540),(3060,135,-1920)),0,0,169⟩
/-- Rotation entry 4554 in the panel certificates modulo 241. -/
noncomputable def e241x4554 : Entry :=
  ⟨((495,-3060,-1860),(-3540,-135,-720),(540,1920,-3015)),0,0,170⟩
/-- Rotation entry 4555 in the panel certificates modulo 241. -/
noncomputable def e241x4555 : Entry :=
  ⟨((135,-3060,-1920),(-720,1860,-3015),(3540,495,-540)),0,0,171⟩
/-- Rotation entry 4556 in the panel certificates modulo 241. -/
noncomputable def e241x4556 : Entry := ⟨((3060,495,1860),(-135,3540,-720),(-1920,540,3015)),0,0,172⟩
/-- Rotation entry 4557 in the panel certificates modulo 241. -/
noncomputable def e241x4557 : Entry :=
  ⟨((135,-720,-3540),(-3060,1860,-495),(1920,3015,-540)),0,0,173⟩
/-- Rotation entry 4558 in the panel certificates modulo 241. -/
noncomputable def e241x4558 : Entry :=
  ⟨((720,3015,1860),(-135,1920,-3060),(3540,-540,-495)),0,0,174⟩
/-- Rotation entry 4559 in the panel certificates modulo 241. -/
noncomputable def e241x4559 : Entry := ⟨((3540,540,495),(-720,3015,1860),(135,1920,-3060)),0,0,175⟩
/-- Rotation entry 4560 in the panel certificates modulo 241. -/
noncomputable def e241x4560 : Entry :=
  ⟨((1380,-1440,3015),(2340,2745,240),(2385,-1860,-1980)),0,0,179⟩
/-- Rotation entry 4561 in the panel certificates modulo 241. -/
noncomputable def e241x4561 : Entry :=
  ⟨((1860,2745,1440),(1980,240,-3015),(2385,-2340,1380)),0,0,180⟩
/-- Rotation entry 4562 in the panel certificates modulo 241. -/
noncomputable def e241x4562 : Entry :=
  ⟨((2385,1380,2340),(-1980,3015,240),(1860,1440,-2745)),0,0,184⟩
/-- Rotation entry 4563 in the panel certificates modulo 241. -/
noncomputable def e241x4563 : Entry :=
  ⟨((2385,2340,-1380),(-1860,2745,1440),(-1980,240,-3015)),0,0,185⟩
/-- Rotation entry 4564 in the panel certificates modulo 241. -/
noncomputable def e241x4564 : Entry :=
  ⟨((135,-3600,-300),(2400,-135,2700),(2700,300,-2385)),0,0,187⟩
/-- Rotation entry 4565 in the panel certificates modulo 241. -/
noncomputable def e241x4565 : Entry := ⟨((3600,-135,-300),(300,2700,2385),(135,-2400,2700)),0,0,188⟩
/-- Rotation entry 4566 in the panel certificates modulo 241. -/
noncomputable def e241x4566 : Entry :=
  ⟨((135,-2700,-2400),(300,-2385,2700),(3600,300,-135)),0,0,189⟩
/-- Rotation entry 4567 in the panel certificates modulo 241. -/
noncomputable def e241x4567 : Entry := ⟨((3600,135,300),(-135,-2400,2700),(-300,2700,2385)),0,0,193⟩
/-- Rotation entry 4568 in the panel certificates modulo 241. -/
noncomputable def e241x4568 : Entry := ⟨((2700,-300,2385),(135,3600,300),(-2400,-135,2700)),0,0,194⟩
/-- Rotation entry 4569 in the panel certificates modulo 241. -/
noncomputable def e241x4569 : Entry :=
  ⟨((2385,-2700,-300),(-2700,-2400,135),(-300,135,-3600)),0,0,195⟩
/-- Rotation entry 4570 in the panel certificates modulo 241. -/
noncomputable def e241x4570 : Entry :=
  ⟨((2700,-135,-2400),(-2385,300,-2700),(-300,-3600,-135)),0,0,196⟩
/-- Rotation entry 4571 in the panel certificates modulo 241. -/
noncomputable def e241x4571 : Entry := ⟨((2700,135,2400),(-300,3600,135),(-2385,-300,2700)),0,0,197⟩
/-- Rotation entry 4572 in the panel certificates modulo 241. -/
noncomputable def e241x4572 : Entry := ⟨((2385,2700,300),(-300,-135,3600),(2700,-2400,135)),0,0,198⟩
/-- Rotation entry 4573 in the panel certificates modulo 241. -/
noncomputable def e241x4573 : Entry :=
  ⟨((2700,135,-2400),(-2385,-300,-2700),(300,-3600,135)),0,0,199⟩
/-- Rotation entry 4574 in the panel certificates modulo 241. -/
noncomputable def e241x4574 : Entry :=
  ⟨((2700,-2400,-135),(-300,-135,-3600),(2385,2700,-300)),0,0,200⟩
/-- Rotation entry 4575 in the panel certificates modulo 241. -/
noncomputable def e241x4575 : Entry :=
  ⟨((2385,-2700,300),(-2700,-2400,-135),(300,-135,-3600)),0,0,201⟩
/-- Rotation entry 4576 in the panel certificates modulo 241. -/
noncomputable def e241x4576 : Entry := ⟨((3600,135,-300),(-300,2700,-2385),(135,2400,2700)),0,0,203⟩
/-- Rotation entry 4577 in the panel certificates modulo 241. -/
noncomputable def e241x4577 : Entry :=
  ⟨((2700,-300,-2385),(-2400,-135,-2700),(135,3600,-300)),0,0,204⟩
/-- Rotation entry 4578 in the panel certificates modulo 241. -/
noncomputable def e241x4578 : Entry :=
  ⟨((-135,-300,-3600),(2700,2385,-300),(2400,-2700,135)),0,0,205⟩
/-- Rotation entry 4579 in the panel certificates modulo 241. -/
noncomputable def e241x4579 : Entry := ⟨((3600,-300,-135),(135,2700,-2400),(300,2385,2700)),0,0,206⟩
/-- Rotation entry 4580 in the panel certificates modulo 241. -/
noncomputable def e241x4580 : Entry := ⟨((-135,2700,-2400),(-300,2385,2700),(3600,300,135)),0,0,207⟩
/-- Rotation entry 4581 in the panel certificates modulo 241. -/
noncomputable def e241x4581 : Entry :=
  ⟨((2400,2700,-135),(-2700,2385,-300),(135,-300,-3600)),0,0,208⟩
/-- Rotation entry 4582 in the panel certificates modulo 241. -/
noncomputable def e241x4582 : Entry := ⟨((2700,300,2385),(135,-3600,300),(2400,-135,-2700)),0,0,209⟩
/-- Rotation entry 4583 in the panel certificates modulo 241. -/
noncomputable def e241x4583 : Entry :=
  ⟨((1455,3060,1260),(1260,-1785,2880),(3060,-720,-1785)),0,0,211⟩
/-- Rotation entry 4584 in the panel certificates modulo 241. -/
noncomputable def e241x4584 : Entry :=
  ⟨((1455,-1260,3060),(-1260,2880,1785),(3060,1785,-720)),0,0,213⟩
/-- Rotation entry 4585 in the panel certificates modulo 241. -/
noncomputable def e241x4585 : Entry :=
  ⟨((1260,1785,-2880),(-1455,3060,1260),(3060,720,1785)),0,0,214⟩
/-- Rotation entry 4586 in the panel certificates modulo 241. -/
noncomputable def e241x4586 : Entry :=
  ⟨((2880,1260,-1785),(-1785,3060,-720),(-1260,-1455,-3060)),0,0,215⟩
/-- Rotation entry 4587 in the panel certificates modulo 241. -/
noncomputable def e241x4587 : Entry :=
  ⟨((3060,1455,-1260),(-1785,1260,-2880),(-720,3060,1785)),0,0,216⟩
/-- Rotation entry 4588 in the panel certificates modulo 241. -/
noncomputable def e241x4588 : Entry :=
  ⟨((1785,-2880,-1260),(-3060,-1260,-1455),(720,1785,-3060)),0,0,217⟩
/-- Rotation entry 4589 in the panel certificates modulo 241. -/
noncomputable def e241x4589 : Entry :=
  ⟨((1785,-720,-3060),(-2880,-1785,-1260),(-1260,3060,-1455)),0,0,219⟩
/-- Rotation entry 4590 in the panel certificates modulo 241. -/
noncomputable def e241x4590 : Entry :=
  ⟨((1260,-1455,-3060),(1785,3060,-720),(2880,-1260,1785)),0,0,222⟩
/-- Rotation entry 4591 in the panel certificates modulo 241. -/
noncomputable def e241x4591 : Entry :=
  ⟨((3060,-1455,-1260),(1785,1260,2880),(-720,-3060,1785)),0,0,223⟩
/-- Rotation entry 4592 in the panel certificates modulo 241. -/
noncomputable def e241x4592 : Entry :=
  ⟨((2880,1785,-1260),(-1785,720,-3060),(1260,-3060,-1455)),0,0,225⟩
/-- Rotation entry 4593 in the panel certificates modulo 241. -/
noncomputable def e241x4593 : Entry :=
  ⟨((1785,-2880,1260),(-720,-1785,-3060),(3060,1260,-1455)),0,0,227⟩
/-- Rotation entry 4594 in the panel certificates modulo 241. -/
noncomputable def e241x4594 : Entry :=
  ⟨((1785,-3060,-720),(-2880,-1260,-1785),(1260,1455,-3060)),0,0,229⟩
/-- Rotation entry 4595 in the panel certificates modulo 241. -/
noncomputable def e241x4595 : Entry :=
  ⟨((1785,-1260,-2880),(720,-3060,1785),(3060,1455,1260)),0,0,230⟩
/-- Rotation entry 4596 in the panel certificates modulo 241. -/
noncomputable def e241x4596 : Entry :=
  ⟨((3060,1785,720),(-1455,1260,3060),(1260,-2880,1785)),0,0,231⟩
/-- Rotation entry 4597 in the panel certificates modulo 241. -/
noncomputable def e241x4597 : Entry :=
  ⟨((1455,-3060,1260),(-3060,-720,1785),(1260,1785,2880)),0,0,232⟩
/-- Rotation entry 4598 in the panel certificates modulo 241. -/
noncomputable def e241x4598 : Entry := ⟨((3600,240,-225),(-240,225,-3600),(-225,3600,240)),0,0,235⟩
/-- Rotation entry 4599 in the panel certificates modulo 241. -/
noncomputable def e241x4599 : Entry :=
  ⟨((-225,-3600,-240),(-240,-225,3600),(3600,-240,225)),0,0,238⟩
/-- Rotation entry 4600 in the panel certificates modulo 241. -/
noncomputable def e241x4600 : Entry := ⟨((3600,225,-240),(225,240,3600),(-240,3600,-225)),0,0,239⟩
/-- Rotation entry 4601 in the panel certificates modulo 241. -/
noncomputable def e241x4601 : Entry := ⟨((-225,-3600,240),(240,225,3600),(3600,-240,-225)),0,0,240⟩
/-- Rotation entry 4602 in the panel certificates modulo 241. -/
noncomputable def e241x4602 : Entry :=
  ⟨((240,-225,-3600),(-3600,-240,-225),(225,-3600,240)),0,0,241⟩
/-- Rotation entry 4603 in the panel certificates modulo 241. -/
noncomputable def e241x4603 : Entry :=
  ⟨((225,-240,-3600),(-3600,225,-240),(-240,-3600,225)),0,0,242⟩
/-- Rotation entry 4604 in the panel certificates modulo 241. -/
noncomputable def e241x4604 : Entry := ⟨((485,3190,-1630),(-1370,1685,2890),(3310,230,1435)),3,0,13⟩
/-- Rotation entry 4605 in the panel certificates modulo 241. -/
noncomputable def e241x4605 : Entry := ⟨((2635,-1750,1750),(-1750,490,3125),(1750,3125,490)),3,0,14⟩
/-- Rotation entry 4606 in the panel certificates modulo 241. -/
noncomputable def e241x4606 : Entry :=
  ⟨((1685,-1370,-2890),(230,3310,-1435),(-3190,-485,-1630)),3,0,36⟩
/-- Rotation entry 4607 in the panel certificates modulo 241. -/
noncomputable def e241x4607 : Entry := ⟨((190,-190,-3605),(-5,-3610,190),(3610,5,190)),3,0,43⟩
/-- Rotation entry 4608 in the panel certificates modulo 241. -/
noncomputable def e241x4608 : Entry := ⟨((2890,1370,-1685),(-1435,3310,230),(1630,485,3190)),3,0,46⟩
/-- Rotation entry 4609 in the panel certificates modulo 241. -/
noncomputable def e241x4609 : Entry :=
  ⟨((1850,1150,2885),(-1490,3275,-350),(2725,1010,-2150)),3,0,52⟩
/-- Rotation entry 4610 in the panel certificates modulo 241. -/
noncomputable def e241x4610 : Entry :=
  ⟨((2690,-1835,-1570),(635,-1730,3110),(2330,2590,965)),3,0,53⟩
/-- Rotation entry 4611 in the panel certificates modulo 241. -/
noncomputable def e241x4611 : Entry :=
  ⟨((1570,-1510,-2885),(-2315,-2770,190),(2290,-1765,2170)),3,0,57⟩
/-- Rotation entry 4612 in the panel certificates modulo 241. -/
noncomputable def e241x4612 : Entry :=
  ⟨((1595,-590,-3190),(-3010,-1595,-1210),(-1210,3190,-1195)),3,0,58⟩
/-- Rotation entry 4613 in the panel certificates modulo 241. -/
noncomputable def e241x4613 : Entry :=
  ⟨((3010,-1210,-1595),(-1595,-3190,-590),(1210,-1195,3190)),3,0,60⟩
/-- Rotation entry 4614 in the panel certificates modulo 241. -/
noncomputable def e241x4614 : Entry := ⟨((3250,-1510,475),(1450,3275,490),(-635,-250,3550)),3,0,63⟩
/-- Rotation entry 4615 in the panel certificates modulo 241. -/
noncomputable def e241x4615 : Entry :=
  ⟨((2410,155,-2690),(-1205,3290,-890),(2410,1490,2245)),3,0,65⟩
/-- Rotation entry 4616 in the panel certificates modulo 241. -/
noncomputable def e241x4616 : Entry :=
  ⟨((2170,2885,190),(1765,-1510,2770),(2290,-1570,-2315)),3,0,70⟩
/-- Rotation entry 4617 in the panel certificates modulo 241. -/
noncomputable def e241x4617 : Entry :=
  ⟨((2885,-2150,350),(1850,2725,1490),(-1150,-1010,3275)),3,0,93⟩
/-- Rotation entry 4618 in the panel certificates modulo 241. -/
noncomputable def e241x4618 : Entry :=
  ⟨((1685,3190,230),(-1370,485,3310),(2890,-1630,1435)),3,0,100⟩
/-- Rotation entry 4619 in the panel certificates modulo 241. -/
noncomputable def e241x4619 : Entry :=
  ⟨((1210,1835,-2870),(-530,3110,1765),(-3365,170,-1310)),3,0,102⟩
/-- Rotation entry 4620 in the panel certificates modulo 241. -/
noncomputable def e241x4620 : Entry :=
  ⟨((2635,2450,-350),(-350,875,3490),(-2450,2510,-875)),3,0,105⟩
/-- Rotation entry 4621 in the panel certificates modulo 241. -/
noncomputable def e241x4621 : Entry :=
  ⟨((2885,2170,-190),(-1510,1765,-2770),(-1570,2290,2315)),3,0,111⟩
/-- Rotation entry 4622 in the panel certificates modulo 241. -/
noncomputable def e241x4622 : Entry :=
  ⟨((3110,-170,1835),(-1765,-1310,2870),(530,-3365,-1210)),3,0,113⟩
/-- Rotation entry 4623 in the panel certificates modulo 241. -/
noncomputable def e241x4623 : Entry := ⟨((3490,-490,805),(910,2555,-2390),(-245,2510,2590)),3,0,121⟩
/-- Rotation entry 4624 in the panel certificates modulo 241. -/
noncomputable def e241x4624 : Entry :=
  ⟨((2870,-1835,-1210),(-1765,-3110,530),(1310,-170,3365)),3,0,128⟩
/-- Rotation entry 4625 in the panel certificates modulo 241. -/
noncomputable def e241x4625 : Entry :=
  ⟨((1630,-1435,2890),(-485,-3310,-1370),(3190,230,-1685)),3,0,130⟩
/-- Rotation entry 4626 in the panel certificates modulo 241. -/
noncomputable def e241x4626 : Entry := ⟨((475,-3550,490),(3250,635,1450),(1510,-250,-3275)),3,0,142⟩
/-- Rotation entry 4627 in the panel certificates modulo 241. -/
noncomputable def e241x4627 : Entry := ⟨((3410,805,890),(-1045,3310,1010),(590,1210,-3355)),3,0,144⟩
/-- Rotation entry 4628 in the panel certificates modulo 241. -/
noncomputable def e241x4628 : Entry :=
  ⟨((1870,2165,-2210),(715,2210,2770),(3010,-1870,715)),3,0,146⟩
/-- Rotation entry 4629 in the panel certificates modulo 241. -/
noncomputable def e241x4629 : Entry :=
  ⟨((2150,-350,2885),(1010,-3275,-1150),(2725,1490,-1850)),3,0,147⟩
/-- Rotation entry 4630 in the panel certificates modulo 241. -/
noncomputable def e241x4630 : Entry :=
  ⟨((2770,-1765,1510),(-2315,-2290,1570),(190,-2170,-2885)),3,0,158⟩
/-- Rotation entry 4631 in the panel certificates modulo 241. -/
noncomputable def e241x4631 : Entry :=
  ⟨((3310,1370,-485),(-230,1685,3190),(1435,-2890,1630)),3,0,159⟩
/-- Rotation entry 4632 in the panel certificates modulo 241. -/
noncomputable def e241x4632 : Entry :=
  ⟨((-1010,-85,-3470),(1930,2990,-635),(2885,-2030,-790)),3,0,160⟩
/-- Rotation entry 4633 in the panel certificates modulo 241. -/
noncomputable def e241x4633 : Entry :=
  ⟨((1750,1925,-2510),(550,-3010,-1925),(3115,-550,1750)),3,0,168⟩
/-- Rotation entry 4634 in the panel certificates modulo 241. -/
noncomputable def e241x4634 : Entry :=
  ⟨((3355,590,1210),(-1010,-1045,3310),(-890,3410,805)),3,0,181⟩
/-- Rotation entry 4635 in the panel certificates modulo 241. -/
noncomputable def e241x4635 : Entry :=
  ⟨((1450,-3250,-635),(490,-475,3550),(-3275,-1510,250)),3,0,182⟩
/-- Rotation entry 4636 in the panel certificates modulo 241. -/
noncomputable def e241x4636 : Entry :=
  ⟨((1730,3115,-610),(2690,-1070,2165),(1685,-1490,-2830)),3,0,186⟩
/-- Rotation entry 4637 in the panel certificates modulo 241. -/
noncomputable def e241x4637 : Entry :=
  ⟨((2590,-805,-2390),(-245,-3490,910),(-2510,-490,-2555)),3,0,191⟩
/-- Rotation entry 4638 in the panel certificates modulo 241. -/
noncomputable def e241x4638 : Entry :=
  ⟨((2645,2290,-910),(-1090,-110,-3445),(2210,-2795,-610)),3,0,192⟩
/-- Rotation entry 4639 in the panel certificates modulo 241. -/
noncomputable def e241x4639 : Entry :=
  ⟨((2395,-2590,790),(-2690,-2155,1090),(310,1310,3355)),3,0,202⟩
/-- Rotation entry 4640 in the panel certificates modulo 241. -/
noncomputable def e241x4640 : Entry :=
  ⟨((2165,610,-2830),(1070,3115,1490),(2690,-1730,1685)),3,0,218⟩
/-- Rotation entry 4641 in the panel certificates modulo 241. -/
noncomputable def e241x4641 : Entry :=
  ⟨((2155,-2590,-1310),(1090,-790,3355),(-2690,-2395,310)),3,0,221⟩
/-- Rotation entry 4642 in the panel certificates modulo 241. -/
noncomputable def e241x4642 : Entry :=
  ⟨((2690,310,-2395),(-2155,-1310,-2590),(-1090,3355,-790)),3,0,226⟩
/-- Rotation entry 4643 in the panel certificates modulo 241. -/
noncomputable def e241x4643 : Entry :=
  ⟨((650,-1925,2990),(-1150,-2990,-1675),(3365,-650,-1150)),3,0,233⟩
/-- Rotation entry 4644 in the panel certificates modulo 241. -/
noncomputable def e241x4644 : Entry :=
  ⟨((2330,1210,-2485),(-1510,-2165,-2470),(-2315,2630,-890)),3,0,236⟩
/-- Rotation entry 4645 in the panel certificates modulo 241. -/
noncomputable def e241x4645 : Entry :=
  ⟨((2635,-2170,-1190),(-1190,-2635,2170),(2170,1190,2635)),3,0,237⟩
/-- Rotation entry 4646 in the panel certificates modulo 241. -/
noncomputable def e241x4646 : Entry := ⟨((2745,1596,-1728),(1860,153,3096),(-1440,3240,705)),0,6,54⟩
/-- Rotation entry 4647 in the panel certificates modulo 241. -/
noncomputable def e241x4647 : Entry :=
  ⟨((1800,-2508,-1881),(-3135,-1440,-1080),(0,2169,-2892)),0,6,56⟩
/-- Rotation entry 4648 in the panel certificates modulo 241. -/
noncomputable def e241x4648 : Entry :=
  ⟨((2700,1839,1548),(-300,-2052,2961),(-2385,2340,1380)),0,6,74⟩
/-- Rotation entry 4649 in the panel certificates modulo 241. -/
noncomputable def e241x4649 : Entry := ⟨((495,-348,3564),(540,3564,273),(3540,-495,-540)),0,6,84⟩
/-- Rotation entry 4650 in the panel certificates modulo 241. -/
noncomputable def e241x4650 : Entry := ⟨((540,273,-3564),(-3540,540,-495),(-495,-3564,-348)),0,6,88⟩
/-- Rotation entry 4651 in the panel certificates modulo 241. -/
noncomputable def e241x4651 : Entry :=
  ⟨((2535,-1692,-1944),(-2520,-1056,-2367),(-540,-3015,1920)),0,6,96⟩
/-- Rotation entry 4652 in the panel certificates modulo 241. -/
noncomputable def e241x4652 : Entry :=
  ⟨((3060,-135,-1920),(1785,1548,2736),(-720,3264,-1377)),0,6,98⟩
/-- Rotation entry 4653 in the panel certificates modulo 241. -/
noncomputable def e241x4653 : Entry :=
  ⟨((3015,-1440,-1380),(-1440,159,-3312),(1380,3312,-441)),0,6,117⟩
/-- Rotation entry 4654 in the panel certificates modulo 241. -/
noncomputable def e241x4654 : Entry :=
  ⟨((3015,1860,720),(-720,2232,-2751),(1860,-2151,-2232)),0,6,122⟩
/-- Rotation entry 4655 in the panel certificates modulo 241. -/
noncomputable def e241x4655 : Entry :=
  ⟨((2520,-1953,1704),(-2265,-504,2772),(1260,3000,1575)),0,6,129⟩
/-- Rotation entry 4656 in the panel certificates modulo 241. -/
noncomputable def e241x4656 : Entry :=
  ⟨((1860,1980,2385),(495,2556,-2508),(3060,-1617,-1044)),0,6,156⟩
/-- Rotation entry 4657 in the panel certificates modulo 241. -/
noncomputable def e241x4657 : Entry := ⟨((3600,-321,-72),(-300,-3528,729),(135,720,3540)),0,6,176⟩
/-- Rotation entry 4658 in the panel certificates modulo 241. -/
noncomputable def e241x4658 : Entry := ⟨((-135,-3540,720),(-300,729,3528),(3600,-72,321)),0,6,177⟩
/-- Rotation entry 4659 in the panel certificates modulo 241. -/
noncomputable def e241x4659 : Entry :=
  ⟨((2340,-240,2745),(-2535,1224,2268),(-1080,-3393,624)),0,6,183⟩
/-- Rotation entry 4660 in the panel certificates modulo 241. -/
noncomputable def e241x4660 : Entry := ⟨((720,-3528,-321),(-3540,-729,72),(135,-300,3600)),0,6,190⟩
/-- Rotation entry 4661 in the panel certificates modulo 241. -/
noncomputable def e241x4661 : Entry :=
  ⟨((135,-2400,-2700),(-3060,-1512,1191),(1920,-2241,2088)),0,6,210⟩
/-- Rotation entry 4662 in the panel certificates modulo 241. -/
noncomputable def e241x4662 : Entry :=
  ⟨((2880,-2079,672),(-1785,-2880,-1260),(1260,672,-3321)),0,6,220⟩
/-- Rotation entry 4663 in the panel certificates modulo 241. -/
noncomputable def e241x4663 : Entry :=
  ⟨((3060,-1881,408),(-1785,-3060,-720),(720,408,-3519)),0,6,224⟩
/-- Rotation entry 4664 in the panel certificates modulo 241. -/
noncomputable def e241x4664 : Entry :=
  ⟨((1785,720,-3060),(-3060,-408,-1881),(720,-3519,-408)),0,6,228⟩
/-- Rotation entry 4665 in the panel certificates modulo 241. -/
noncomputable def e241x4665 : Entry :=
  ⟨((3060,-1785,-720),(-1920,-2736,-1377),(-135,-1548,3264)),0,6,234⟩
/-- Rotation entry 4666 in the panel certificates modulo 241. -/
noncomputable def e241x4666 : Entry :=
  ⟨((1450,1442,-2981),(490,3125,1750),(-3275,1106,-1058)),3,6,44⟩
/-- Rotation entry 4667 in the panel certificates modulo 241. -/
noncomputable def e241x4667 : Entry :=
  ⟨((1595,-2198,-2386),(-3010,-11,-2002),(-1210,-2870,1835)),3,6,78⟩
/-- Rotation entry 4668 in the panel certificates modulo 241. -/
noncomputable def e241x4668 : Entry :=
  ⟨((2885,-1454,1622),(-1510,-3275,-250),(-1570,478,3221)),3,6,125⟩
/-- Rotation entry 4669 in the panel certificates modulo 241. -/
noncomputable def e241x4669 : Entry :=
  ⟨((1210,-3397,-254),(-530,-454,3547),(-3365,-1150,-650)),3,6,212⟩
/-- Rotation entry 4670 in the panel certificates modulo 241. -/
noncomputable def e241x4670 : Entry := ⟨((3615,0,0),(0,-2892,-2169),(0,2169,-2892)),0,6,0⟩
/-- Rotation entry 4671 in the panel certificates modulo 241. -/
noncomputable def e241x4671 : Entry :=
  ⟨((482,-2410,-2651),(-3374,-1205,482),(1205,-2410,2410)),2,3,0⟩
/-- Rotation entry 4672 in the panel certificates modulo 241. -/
noncomputable def e241x4672 : Entry := ⟨((2651,2410,482),(482,-1205,3374),(-2410,2410,1205)),3,3,0⟩
/-- Rotation entry 4673 in the panel certificates modulo 241. -/
noncomputable def e241x4673 : Entry := ⟨((482,2410,-2651),(1205,2410,2410),(-3374,1205,482)),4,3,0⟩
/-- Rotation entry 4674 in the panel certificates modulo 241. -/
noncomputable def e241x4674 : Entry :=
  ⟨((2410,-1205,-2410),(2410,2410,1205),(1205,-2410,2410)),2,0,0⟩
/-- Rotation entry 4675 in the panel certificates modulo 241. -/
noncomputable def e241x4675 : Entry := ⟨((-2892,0,-2169),(0,-3615,0),(2169,0,-2892)),0,3,0⟩
/-- Rotation entry 4676 in the panel certificates modulo 241. -/
noncomputable def e241x4676 : Entry := ⟨((0,0,-3615),(-2169,2892,0),(2892,2169,0)),0,4,0⟩
/-- Rotation entry 4677 in the panel certificates modulo 241. -/
noncomputable def e241x4677 : Entry :=
  ⟨((1205,2410,2410),(-482,-2410,2651),(3374,-1205,-482)),4,3,0⟩
/-- Rotation entry 4678 in the panel certificates modulo 241. -/
noncomputable def e241x4678 : Entry := ⟨((-1260,3345,540),(2520,540,2535),(2265,1260,-2520)),0,0,8⟩
/-- Rotation entry 4679 in the panel certificates modulo 241. -/
noncomputable def e241x4679 : Entry :=
  ⟨((-2340,2535,-1080),(1455,2340,2340),(2340,1080,-2535)),0,0,13⟩
/-- Rotation entry 4680 in the panel certificates modulo 241. -/
noncomputable def e241x4680 : Entry :=
  ⟨((-705,3240,-1440),(3240,1185,1080),(1440,-1080,-3135)),0,0,23⟩
/-- Rotation entry 4681 in the panel certificates modulo 241. -/
noncomputable def e241x4681 : Entry :=
  ⟨((-1440,1080,-3135),(-705,3240,1440),(3240,1185,-1080)),0,0,24⟩
/-- Rotation entry 4682 in the panel certificates modulo 241. -/
noncomputable def e241x4682 : Entry :=
  ⟨((1080,-3135,-1440),(1185,-1080,3240),(3240,1440,-705)),0,0,28⟩
/-- Rotation entry 4683 in the panel certificates modulo 241. -/
noncomputable def e241x4683 : Entry :=
  ⟨((1185,1080,-3240),(-1080,-3135,-1440),(-3240,1440,-705)),0,0,29⟩
/-- Rotation entry 4684 in the panel certificates modulo 241. -/
noncomputable def e241x4684 : Entry :=
  ⟨((-1080,2535,-2340),(2340,2340,1455),(2535,-1080,-2340)),0,0,37⟩
/-- Rotation entry 4685 in the panel certificates modulo 241. -/
noncomputable def e241x4685 : Entry :=
  ⟨((-2535,540,-2520),(540,-3345,-1260),(2520,1260,-2265)),0,0,40⟩
/-- Rotation entry 4686 in the panel certificates modulo 241. -/
noncomputable def e241x4686 : Entry := ⟨((540,3345,1260),(2520,-1260,2265),(2535,540,-2520)),0,0,41⟩
/-- Rotation entry 4687 in the panel certificates modulo 241. -/
noncomputable def e241x4687 : Entry :=
  ⟨((-1080,2340,-2535),(2535,2340,1080),(2340,-1455,-2340)),0,0,46⟩
/-- Rotation entry 4688 in the panel certificates modulo 241. -/
noncomputable def e241x4688 : Entry :=
  ⟨((1440,3240,-705),(-1080,1185,3240),(-3135,1080,-1440)),0,0,52⟩
/-- Rotation entry 4689 in the panel certificates modulo 241. -/
noncomputable def e241x4689 : Entry :=
  ⟨((1080,-3240,-1185),(1440,-705,3240),(3135,1440,-1080)),0,0,55⟩
/-- Rotation entry 4690 in the panel certificates modulo 241. -/
noncomputable def e241x4690 : Entry :=
  ⟨((1260,2265,-2520),(540,2520,2535),(-3345,1260,-540)),0,0,58⟩
/-- Rotation entry 4691 in the panel certificates modulo 241. -/
noncomputable def e241x4691 : Entry := ⟨((3345,540,-1260),(1260,-2520,2265),(540,2535,2520)),0,0,61⟩
/-- Rotation entry 4692 in the panel certificates modulo 241. -/
noncomputable def e241x4692 : Entry :=
  ⟨((1260,-2520,-2265),(-540,-2535,2520),(3345,540,1260)),0,0,62⟩
/-- Rotation entry 4693 in the panel certificates modulo 241. -/
noncomputable def e241x4693 : Entry := ⟨((3615,0,0),(0,-3135,-1800),(0,-1800,3135)),0,0,65⟩
/-- Rotation entry 4694 in the panel certificates modulo 241. -/
noncomputable def e241x4694 : Entry := ⟨((0,-1800,-3135),(-3615,0,0),(0,3135,-1800)),0,0,66⟩
/-- Rotation entry 4695 in the panel certificates modulo 241. -/
noncomputable def e241x4695 : Entry :=
  ⟨((2385,2340,1380),(-1980,240,3015),(-1860,2745,-1440)),0,0,67⟩
/-- Rotation entry 4696 in the panel certificates modulo 241. -/
noncomputable def e241x4696 : Entry :=
  ⟨((300,-1260,-3375),(-3240,-1575,300),(1575,-3000,1260)),0,0,81⟩
/-- Rotation entry 4697 in the panel certificates modulo 241. -/
noncomputable def e241x4697 : Entry := ⟨((135,-1920,-3060),(3540,-540,495),(720,3015,-1860)),0,0,88⟩
/-- Rotation entry 4698 in the panel certificates modulo 241. -/
noncomputable def e241x4698 : Entry :=
  ⟨((-540,3015,-1920),(-3540,-720,-135),(-495,1860,3060)),0,0,93⟩
/-- Rotation entry 4699 in the panel certificates modulo 241. -/
noncomputable def e241x4699 : Entry := ⟨((3060,1920,-135),(-1860,3015,720),(495,-540,3540)),0,0,94⟩
/-- Rotation entry 4700 in the panel certificates modulo 241. -/
noncomputable def e241x4700 : Entry := ⟨((3540,-135,720),(-495,-3060,1860),(-540,1920,3015)),0,0,97⟩
/-- Rotation entry 4701 in the panel certificates modulo 241. -/
noncomputable def e241x4701 : Entry :=
  ⟨((-1260,3375,300),(1575,300,3240),(3000,1260,-1575)),0,0,100⟩
/-- Rotation entry 4702 in the panel certificates modulo 241. -/
noncomputable def e241x4702 : Entry :=
  ⟨((1860,2385,1980),(2745,-2340,240),(1440,1380,-3015)),0,0,103⟩
/-- Rotation entry 4703 in the panel certificates modulo 241. -/
noncomputable def e241x4703 : Entry :=
  ⟨((240,3015,-1980),(-2340,-1380,-2385),(-2745,1440,1860)),0,0,105⟩
/-- Rotation entry 4704 in the panel certificates modulo 241. -/
noncomputable def e241x4704 : Entry :=
  ⟨((-720,-135,-3540),(-3015,1920,540),(1860,3060,-495)),0,0,113⟩
/-- Rotation entry 4705 in the panel certificates modulo 241. -/
noncomputable def e241x4705 : Entry :=
  ⟨((-240,2745,-2340),(3015,1440,1380),(1980,-1860,-2385)),0,0,120⟩
/-- Rotation entry 4706 in the panel certificates modulo 241. -/
noncomputable def e241x4706 : Entry :=
  ⟨((-1860,-495,-3060),(720,-3540,135),(3015,540,-1920)),0,0,121⟩
/-- Rotation entry 4707 in the panel certificates modulo 241. -/
noncomputable def e241x4707 : Entry :=
  ⟨((3015,720,-1860),(540,-3540,-495),(1920,-135,3060)),0,0,123⟩
/-- Rotation entry 4708 in the panel certificates modulo 241. -/
noncomputable def e241x4708 : Entry :=
  ⟨((3015,1380,-1440),(1980,-2385,1860),(-240,-2340,-2745)),0,0,125⟩
/-- Rotation entry 4709 in the panel certificates modulo 241. -/
noncomputable def e241x4709 : Entry :=
  ⟨((1260,3000,1575),(-3375,1260,300),(300,1575,-3240)),0,0,129⟩
/-- Rotation entry 4710 in the panel certificates modulo 241. -/
noncomputable def e241x4710 : Entry :=
  ⟨((300,3240,-1575),(-3375,-300,-1260),(-1260,1575,3000)),0,0,130⟩
/-- Rotation entry 4711 in the panel certificates modulo 241. -/
noncomputable def e241x4711 : Entry :=
  ⟨((3375,300,-1260),(-300,-3240,-1575),(1260,-1575,3000)),0,0,133⟩
/-- Rotation entry 4712 in the panel certificates modulo 241. -/
noncomputable def e241x4712 : Entry :=
  ⟨((1980,1860,-2385),(-240,-2745,-2340),(-3015,1440,-1380)),0,0,143⟩
/-- Rotation entry 4713 in the panel certificates modulo 241. -/
noncomputable def e241x4713 : Entry := ⟨((720,135,-3540),(3015,-1920,540),(1860,3060,495)),0,0,147⟩
/-- Rotation entry 4714 in the panel certificates modulo 241. -/
noncomputable def e241x4714 : Entry :=
  ⟨((1440,-1380,-3015),(1860,-2385,1980),(-2745,-2340,-240)),0,0,152⟩
/-- Rotation entry 4715 in the panel certificates modulo 241. -/
noncomputable def e241x4715 : Entry :=
  ⟨((2745,1440,-1860),(2340,-1380,2385),(240,-3015,-1980)),0,0,154⟩
/-- Rotation entry 4716 in the panel certificates modulo 241. -/
noncomputable def e241x4716 : Entry :=
  ⟨((-1440,3015,-1380),(-1860,-1980,-2385),(2745,240,-2340)),0,0,156⟩
/-- Rotation entry 4717 in the panel certificates modulo 241. -/
noncomputable def e241x4717 : Entry :=
  ⟨((-240,1980,-3015),(-2745,1860,1440),(2340,2385,1380)),0,0,158⟩
/-- Rotation entry 4718 in the panel certificates modulo 241. -/
noncomputable def e241x4718 : Entry :=
  ⟨((1575,-3000,-1260),(-300,1260,-3375),(3240,1575,300)),0,0,162⟩
/-- Rotation entry 4719 in the panel certificates modulo 241. -/
noncomputable def e241x4719 : Entry := ⟨((495,3060,1860),(540,-1920,3015),(3540,-135,-720)),0,0,163⟩
/-- Rotation entry 4720 in the panel certificates modulo 241. -/
noncomputable def e241x4720 : Entry :=
  ⟨((495,3540,-540),(3060,-135,1920),(1860,-720,-3015)),0,0,164⟩
/-- Rotation entry 4721 in the panel certificates modulo 241. -/
noncomputable def e241x4721 : Entry := ⟨((3060,1920,135),(1860,-3015,720),(495,-540,-3540)),0,0,168⟩
/-- Rotation entry 4722 in the panel certificates modulo 241. -/
noncomputable def e241x4722 : Entry :=
  ⟨((-135,3540,-720),(3060,495,1860),(1920,-540,-3015)),0,0,172⟩
/-- Rotation entry 4723 in the panel certificates modulo 241. -/
noncomputable def e241x4723 : Entry :=
  ⟨((135,-720,-3540),(3060,-1860,495),(1920,3015,-540)),0,0,173⟩
/-- Rotation entry 4724 in the panel certificates modulo 241. -/
noncomputable def e241x4724 : Entry := ⟨((-135,1920,-3060),(720,3015,1860),(-3540,540,495)),0,0,174⟩
/-- Rotation entry 4725 in the panel certificates modulo 241. -/
noncomputable def e241x4725 : Entry :=
  ⟨((3060,1860,-495),(1920,-3015,540),(-135,-720,-3540)),0,0,176⟩
/-- Rotation entry 4726 in the panel certificates modulo 241. -/
noncomputable def e241x4726 : Entry := ⟨((720,1860,-3015),(135,3060,1920),(-3540,495,-540)),0,0,178⟩
/-- Rotation entry 4727 in the panel certificates modulo 241. -/
noncomputable def e241x4727 : Entry :=
  ⟨((2340,2745,240),(1380,-1440,3015),(-2385,1860,1980)),0,0,179⟩
/-- Rotation entry 4728 in the panel certificates modulo 241. -/
noncomputable def e241x4728 : Entry :=
  ⟨((1980,240,-3015),(-2385,2340,-1380),(1860,2745,1440)),0,0,180⟩
/-- Rotation entry 4729 in the panel certificates modulo 241. -/
noncomputable def e241x4729 : Entry :=
  ⟨((-1860,1440,-2745),(-1980,-3015,-240),(2385,-1380,-2340)),0,0,181⟩
/-- Rotation entry 4730 in the panel certificates modulo 241. -/
noncomputable def e241x4730 : Entry :=
  ⟨((-2385,1980,-1860),(1380,3015,1440),(2340,240,-2745)),0,0,182⟩
/-- Rotation entry 4731 in the panel certificates modulo 241. -/
noncomputable def e241x4731 : Entry :=
  ⟨((-2340,240,-2745),(-1380,3015,1440),(2385,1980,-1860)),0,0,183⟩
/-- Rotation entry 4732 in the panel certificates modulo 241. -/
noncomputable def e241x4732 : Entry := ⟨((135,3600,300),(2700,-300,2385),(2400,135,-2700)),0,0,194⟩
/-- Rotation entry 4733 in the panel certificates modulo 241. -/
noncomputable def e241x4733 : Entry := ⟨((-300,3600,135),(2700,135,2400),(2385,300,-2700)),0,0,197⟩
/-- Rotation entry 4734 in the panel certificates modulo 241. -/
noncomputable def e241x4734 : Entry :=
  ⟨((-300,-135,-3600),(-2700,2400,135),(-2385,-2700,300)),0,0,200⟩
/-- Rotation entry 4735 in the panel certificates modulo 241. -/
noncomputable def e241x4735 : Entry :=
  ⟨((2385,-300,-2700),(2700,-135,2400),(-300,-3600,135)),0,0,202⟩
/-- Rotation entry 4736 in the panel certificates modulo 241. -/
noncomputable def e241x4736 : Entry :=
  ⟨((135,3600,-300),(-2700,300,2385),(-2400,-135,-2700)),0,0,204⟩
/-- Rotation entry 4737 in the panel certificates modulo 241. -/
noncomputable def e241x4737 : Entry :=
  ⟨((-135,-300,-3600),(-2700,-2385,300),(2400,-2700,135)),0,0,205⟩
/-- Rotation entry 4738 in the panel certificates modulo 241. -/
noncomputable def e241x4738 : Entry :=
  ⟨((300,2700,-2385),(-3600,135,-300),(-135,2400,2700)),0,0,210⟩
/-- Rotation entry 4739 in the panel certificates modulo 241. -/
noncomputable def e241x4739 : Entry :=
  ⟨((3060,1785,-720),(-1260,2880,1785),(1455,-1260,3060)),0,0,213⟩
/-- Rotation entry 4740 in the panel certificates modulo 241. -/
noncomputable def e241x4740 : Entry :=
  ⟨((-1785,3060,-720),(1260,1455,3060),(2880,1260,-1785)),0,0,215⟩
/-- Rotation entry 4741 in the panel certificates modulo 241. -/
noncomputable def e241x4741 : Entry :=
  ⟨((1785,2880,1260),(-3060,1260,1455),(-720,1785,-3060)),0,0,220⟩
/-- Rotation entry 4742 in the panel certificates modulo 241. -/
noncomputable def e241x4742 : Entry :=
  ⟨((1260,-1455,-3060),(2880,-1260,1785),(1785,3060,-720)),0,0,222⟩
/-- Rotation entry 4743 in the panel certificates modulo 241. -/
noncomputable def e241x4743 : Entry :=
  ⟨((2880,1785,-1260),(-1260,3060,1455),(1785,-720,3060)),0,0,225⟩
/-- Rotation entry 4744 in the panel certificates modulo 241. -/
noncomputable def e241x4744 : Entry :=
  ⟨((1785,-3060,-720),(2880,1260,1785),(1260,1455,-3060)),0,0,229⟩
/-- Rotation entry 4745 in the panel certificates modulo 241. -/
noncomputable def e241x4745 : Entry :=
  ⟨((3060,720,-1785),(1455,-3060,1260),(-1260,-1785,-2880)),0,0,232⟩
/-- Rotation entry 4746 in the panel certificates modulo 241. -/
noncomputable def e241x4746 : Entry :=
  ⟨((1455,3060,-1260),(-3060,720,-1785),(-1260,1785,2880)),0,0,233⟩
/-- Rotation entry 4747 in the panel certificates modulo 241. -/
noncomputable def e241x4747 : Entry := ⟨((3600,240,-225),(240,-225,3600),(-225,3600,240)),0,0,235⟩
/-- Rotation entry 4748 in the panel certificates modulo 241. -/
noncomputable def e241x4748 : Entry := ⟨((240,3600,225),(225,-240,3600),(3600,-225,-240)),0,0,236⟩
/-- Rotation entry 4749 in the panel certificates modulo 241. -/
noncomputable def e241x4749 : Entry := ⟨((-240,3600,225),(-3600,-225,-240),(225,240,-3600)),0,0,237⟩
/-- Rotation entry 4750 in the panel certificates modulo 241. -/
noncomputable def e241x4750 : Entry :=
  ⟨((3600,-240,-225),(-225,-3600,240),(-240,-225,-3600)),0,0,240⟩
/-- Rotation entry 4751 in the panel certificates modulo 241. -/
noncomputable def e241x4751 : Entry := ⟨((190,3610,5),(190,-5,-3610),(3605,-190,190)),2,0,14⟩
/-- Rotation entry 4752 in the panel certificates modulo 241. -/
noncomputable def e241x4752 : Entry :=
  ⟨((2590,1285,-2170),(430,-3290,-1435),(2485,-770,2510)),2,0,27⟩
/-- Rotation entry 4753 in the panel certificates modulo 241. -/
noncomputable def e241x4753 : Entry := ⟨((-5,190,-3610),(190,-3605,-190),(3610,190,5)),2,0,36⟩
/-- Rotation entry 4754 in the panel certificates modulo 241. -/
noncomputable def e241x4754 : Entry :=
  ⟨((2890,-1685,1370),(1630,3190,485),(1435,-230,-3310)),2,0,44⟩
/-- Rotation entry 4755 in the panel certificates modulo 241. -/
noncomputable def e241x4755 : Entry :=
  ⟨((1850,-1150,-2885),(-2725,1010,-2150),(1490,3275,-350)),2,0,53⟩
/-- Rotation entry 4756 in the panel certificates modulo 241. -/
noncomputable def e241x4756 : Entry :=
  ⟨((-1595,-590,-3190),(-3010,1595,1210),(1210,3190,-1195)),2,0,63⟩
/-- Rotation entry 4757 in the panel certificates modulo 241. -/
noncomputable def e241x4757 : Entry :=
  ⟨((1435,2170,2510),(430,2590,-2485),(3290,-1285,-770)),2,0,73⟩
/-- Rotation entry 4758 in the panel certificates modulo 241. -/
noncomputable def e241x4758 : Entry :=
  ⟨((2630,-1210,-2165),(890,-2485,2470),(2315,2330,1510)),2,0,82⟩
/-- Rotation entry 4759 in the panel certificates modulo 241. -/
noncomputable def e241x4759 : Entry :=
  ⟨((3275,-1150,-1010),(1490,1850,2725),(350,2885,-2150)),2,0,83⟩
/-- Rotation entry 4760 in the panel certificates modulo 241. -/
noncomputable def e241x4760 : Entry :=
  ⟨((2690,2330,-635),(-1570,965,-3110),(1835,-2590,-1730)),2,0,84⟩
/-- Rotation entry 4761 in the panel certificates modulo 241. -/
noncomputable def e241x4761 : Entry :=
  ⟨((2590,-245,2510),(-805,-3490,490),(2390,-910,-2555)),2,0,86⟩
/-- Rotation entry 4762 in the panel certificates modulo 241. -/
noncomputable def e241x4762 : Entry :=
  ⟨((2885,2150,-350),(-1150,1010,-3275),(1850,-2725,-1490)),2,0,96⟩
/-- Rotation entry 4763 in the panel certificates modulo 241. -/
noncomputable def e241x4763 : Entry := ⟨((635,-790,-3470),(-1930,2885,-1010),(2990,2030,85)),2,0,98⟩
/-- Rotation entry 4764 in the panel certificates modulo 241. -/
noncomputable def e241x4764 : Entry :=
  ⟨((635,-1930,-2990),(-790,2885,-2030),(3470,1010,85)),2,0,102⟩
/-- Rotation entry 4765 in the panel certificates modulo 241. -/
noncomputable def e241x4765 : Entry := ⟨((-635,3250,-1450),(250,1510,3275),(3550,475,-490)),2,0,106⟩
/-- Rotation entry 4766 in the panel certificates modulo 241. -/
noncomputable def e241x4766 : Entry :=
  ⟨((-805,890,-3410),(-1210,-3355,-590),(-3310,1010,1045)),2,0,109⟩
/-- Rotation entry 4767 in the panel certificates modulo 241. -/
noncomputable def e241x4767 : Entry :=
  ⟨((1045,-1010,-3310),(-590,3355,-1210),(-3410,-890,-805)),2,0,111⟩
/-- Rotation entry 4768 in the panel certificates modulo 241. -/
noncomputable def e241x4768 : Entry :=
  ⟨((3110,-1570,-965),(1730,1835,2590),(635,2690,-2330)),2,0,114⟩
/-- Rotation entry 4769 in the panel certificates modulo 241. -/
noncomputable def e241x4769 : Entry :=
  ⟨((2645,-1090,-2210),(-2290,110,-2795),(-910,-3445,610)),2,0,122⟩
/-- Rotation entry 4770 in the panel certificates modulo 241. -/
noncomputable def e241x4770 : Entry :=
  ⟨((-1510,2330,-2315),(-2165,1210,2630),(2470,2485,890)),2,0,128⟩
/-- Rotation entry 4771 in the panel certificates modulo 241. -/
noncomputable def e241x4771 : Entry :=
  ⟨((1925,-1750,-2510),(-550,-3115,1750),(-3010,-550,-1925)),2,0,140⟩
/-- Rotation entry 4772 in the panel certificates modulo 241. -/
noncomputable def e241x4772 : Entry :=
  ⟨((1190,3410,-155),(-3410,1195,110),(-155,-110,-3610)),2,0,142⟩
/-- Rotation entry 4773 in the panel certificates modulo 241. -/
noncomputable def e241x4773 : Entry :=
  ⟨((1870,3010,-715),(-2165,1870,2210),(-2210,715,-2770)),2,0,166⟩
/-- Rotation entry 4774 in the panel certificates modulo 241. -/
noncomputable def e241x4774 : Entry :=
  ⟨((155,3410,-1190),(110,-1195,-3410),(3610,-110,155)),2,0,186⟩
/-- Rotation entry 4775 in the panel certificates modulo 241. -/
noncomputable def e241x4775 : Entry :=
  ⟨((2510,-490,-2555),(-2590,-805,-2390),(245,-3490,910)),2,0,190⟩
/-- Rotation entry 4776 in the panel certificates modulo 241. -/
noncomputable def e241x4776 : Entry :=
  ⟨((2410,-1205,-2410),(2245,-890,2690),(-1490,-3290,155)),2,0,192⟩
/-- Rotation entry 4777 in the panel certificates modulo 241. -/
noncomputable def e241x4777 : Entry := ⟨((2645,-910,2290),(-2210,610,2795),(1090,3445,110)),2,0,203⟩
/-- Rotation entry 4778 in the panel certificates modulo 241. -/
noncomputable def e241x4778 : Entry :=
  ⟨((-1310,2155,-2590),(310,-2690,-2395),(3355,1090,-790)),2,0,218⟩
/-- Rotation entry 4779 in the panel certificates modulo 241. -/
noncomputable def e241x4779 : Entry := ⟨((965,-3430,610),(-310,-715,-3530),(3470,890,-485)),2,0,221⟩
/-- Rotation entry 4780 in the panel certificates modulo 241. -/
noncomputable def e241x4780 : Entry := ⟨((3470,485,-890),(965,-610,3430),(-310,3530,715)),2,0,226⟩
/-- Rotation entry 4781 in the panel certificates modulo 241. -/
noncomputable def e241x4781 : Entry := ⟨((3430,610,965),(715,-3530,-310),(-890,-485,3470)),2,0,234⟩
/-- Rotation entry 4782 in the panel certificates modulo 241. -/
noncomputable def e241x4782 : Entry := ⟨((1440,3135,1080),(-2169,0,2892),(2508,-1800,1881)),0,3,21⟩
/-- Rotation entry 4783 in the panel certificates modulo 241. -/
noncomputable def e241x4783 : Entry :=
  ⟨((2676,2385,-468),(2340,-2340,1455),(-657,1380,3276)),0,3,43⟩
/-- Rotation entry 4784 in the panel certificates modulo 241. -/
noncomputable def e241x4784 : Entry := ⟨((1080,1185,-3240),(729,3240,1428),(3372,-1080,729)),0,3,54⟩
/-- Rotation entry 4785 in the panel certificates modulo 241. -/
noncomputable def e241x4785 : Entry :=
  ⟨((-1644,-1575,-2808),(1080,-3240,1185),(3033,300,-1944)),0,3,56⟩
/-- Rotation entry 4786 in the panel certificates modulo 241. -/
noncomputable def e241x4786 : Entry :=
  ⟨((-2352,2520,-1089),(1260,2265,2520),(2439,1260,-2352)),0,3,57⟩
/-- Rotation entry 4787 in the panel certificates modulo 241. -/
noncomputable def e241x4787 : Entry :=
  ⟨((3096,-705,-1728),(153,-3240,1596),(-1860,-1440,-2745)),0,3,70⟩
/-- Rotation entry 4788 in the panel certificates modulo 241. -/
noncomputable def e241x4788 : Entry :=
  ⟨((-468,1455,-3276),(-2676,-2340,-657),(-2385,2340,1380)),0,3,74⟩
/-- Rotation entry 4789 in the panel certificates modulo 241. -/
noncomputable def e241x4789 : Entry :=
  ⟨((1953,-2520,-1704),(-504,-2265,2772),(-3000,-1260,-1575)),0,3,78⟩
/-- Rotation entry 4790 in the panel certificates modulo 241. -/
noncomputable def e241x4790 : Entry :=
  ⟨((1548,1785,2736),(-135,3060,-1920),(3264,-720,-1377)),0,3,89⟩
/-- Rotation entry 4791 in the panel certificates modulo 241. -/
noncomputable def e241x4791 : Entry :=
  ⟨((2556,495,-2508),(-1617,3060,-1044),(-1980,-1860,-2385)),0,3,117⟩
/-- Rotation entry 4792 in the panel certificates modulo 241. -/
noncomputable def e241x4792 : Entry :=
  ⟨((1380,2340,2385),(-657,-2340,2676),(3276,-1455,-468)),0,3,144⟩
/-- Rotation entry 4793 in the panel certificates modulo 241. -/
noncomputable def e241x4793 : Entry :=
  ⟨((3015,-540,-1920),(-1692,-2535,-1944),(-1056,2520,-2367)),0,3,146⟩
/-- Rotation entry 4794 in the panel certificates modulo 241. -/
noncomputable def e241x4794 : Entry :=
  ⟨((1647,-3060,-996),(3204,1455,828),(300,1260,-3375)),0,3,159⟩
/-- Rotation entry 4795 in the panel certificates modulo 241. -/
noncomputable def e241x4795 : Entry :=
  ⟨((1575,1260,-3000),(-1704,-2520,-1953),(-2772,2265,-504)),0,3,160⟩
/-- Rotation entry 4796 in the panel certificates modulo 241. -/
noncomputable def e241x4796 : Entry :=
  ⟨((1920,540,3015),(-2367,2520,1056),(1944,2535,-1692)),0,3,177⟩
/-- Rotation entry 4797 in the panel certificates modulo 241. -/
noncomputable def e241x4797 : Entry :=
  ⟨((2052,-2340,1839),(-300,-2385,-2700),(2961,1380,-1548)),0,3,206⟩
/-- Rotation entry 4798 in the panel certificates modulo 241. -/
noncomputable def e241x4798 : Entry :=
  ⟨((408,-720,-3519),(-3060,1785,-720),(-1881,-3060,408)),0,3,212⟩
/-- Rotation entry 4799 in the panel certificates modulo 241. -/
noncomputable def e241x4799 : Entry :=
  ⟨((1785,3060,720),(-2736,1920,-1377),(1548,-135,-3264)),0,3,224⟩
/-- Rotation entry 4800 in the panel certificates modulo 241. -/
noncomputable def e241x4800 : Entry :=
  ⟨((2880,-1785,1260),(-672,1260,3321),(2079,2880,-672)),0,3,228⟩
/-- Rotation entry 4801 in the panel certificates modulo 241. -/
noncomputable def e241x4801 : Entry := ⟨((3600,-240,225),(36,2745,2352),(327,2340,-2736)),0,3,238⟩
/-- Rotation entry 4802 in the panel certificates modulo 241. -/
noncomputable def e241x4802 : Entry :=
  ⟨((-1450,-490,-3275),(-2981,1750,1058),(1442,3125,-1106)),2,3,60⟩
/-- Rotation entry 4803 in the panel certificates modulo 241. -/
noncomputable def e241x4803 : Entry :=
  ⟨((1301,1010,-3218),(1370,-3310,-485),(-3082,-1045,-1574)),2,3,75⟩
/-- Rotation entry 4804 in the panel certificates modulo 241. -/
noncomputable def e241x4804 : Entry := ⟨((1205,2410,2410),(482,2410,-2651),(3374,-1205,-482)),4,3,0⟩
/-- Rotation entry 4805 in the panel certificates modulo 241. -/
noncomputable def e241x4805 : Entry :=
  ⟨((1440,3135,1080),(705,-1440,3240),(-3240,1080,1185)),0,0,21⟩
/-- Rotation entry 4806 in the panel certificates modulo 241. -/
noncomputable def e241x4806 : Entry :=
  ⟨((2340,1455,-2340),(2535,-2340,1080),(-1080,-2340,-2535)),0,0,36⟩
/-- Rotation entry 4807 in the panel certificates modulo 241. -/
noncomputable def e241x4807 : Entry :=
  ⟨((2340,2340,-1455),(-2535,1080,-2340),(1080,-2535,-2340)),0,0,38⟩
/-- Rotation entry 4808 in the panel certificates modulo 241. -/
noncomputable def e241x4808 : Entry :=
  ⟨((2535,2340,1080),(-1080,2340,-2535),(-2340,1455,2340)),0,0,46⟩
/-- Rotation entry 4809 in the panel certificates modulo 241. -/
noncomputable def e241x4809 : Entry :=
  ⟨((2535,2520,540),(2520,-2265,-1260),(-540,1260,-3345)),0,0,48⟩
/-- Rotation entry 4810 in the panel certificates modulo 241. -/
noncomputable def e241x4810 : Entry := ⟨((1260,2265,2520),(-3345,1260,540),(540,2520,-2535)),0,0,57⟩
/-- Rotation entry 4811 in the panel certificates modulo 241. -/
noncomputable def e241x4811 : Entry :=
  ⟨((2385,1980,1860),(1380,-3015,1440),(-2340,240,2745)),0,0,69⟩
/-- Rotation entry 4812 in the panel certificates modulo 241. -/
noncomputable def e241x4812 : Entry :=
  ⟨((-1575,300,-3240),(3000,-1260,-1575),(1260,3375,-300)),0,0,79⟩
/-- Rotation entry 4813 in the panel certificates modulo 241. -/
noncomputable def e241x4813 : Entry := ⟨((3540,495,540),(720,-1860,-3015),(135,-3060,1920)),0,0,89⟩
/-- Rotation entry 4814 in the panel certificates modulo 241. -/
noncomputable def e241x4814 : Entry :=
  ⟨((-495,3540,540),(-3060,-135,-1920),(1860,720,-3015)),0,0,91⟩
/-- Rotation entry 4815 in the panel certificates modulo 241. -/
noncomputable def e241x4815 : Entry := ⟨((3060,-1920,135),(495,540,-3540),(1860,3015,720)),0,0,95⟩
/-- Rotation entry 4816 in the panel certificates modulo 241. -/
noncomputable def e241x4816 : Entry :=
  ⟨((240,1980,3015),(2340,-2385,1380),(2745,1860,-1440)),0,0,109⟩
/-- Rotation entry 4817 in the panel certificates modulo 241. -/
noncomputable def e241x4817 : Entry :=
  ⟨((1980,2385,-1860),(3015,-1380,1440),(-240,2340,2745)),0,0,112⟩
/-- Rotation entry 4818 in the panel certificates modulo 241. -/
noncomputable def e241x4818 : Entry :=
  ⟨((-300,3240,1575),(-3375,300,-1260),(1260,1575,-3000)),0,0,128⟩
/-- Rotation entry 4819 in the panel certificates modulo 241. -/
noncomputable def e241x4819 : Entry := ⟨((-1920,3060,-135),(540,495,3540),(3015,1860,-720)),0,0,140⟩
/-- Rotation entry 4820 in the panel certificates modulo 241. -/
noncomputable def e241x4820 : Entry :=
  ⟨((1380,-2340,-2385),(-1440,-2745,1860),(3015,-240,1980)),0,0,141⟩
/-- Rotation entry 4821 in the panel certificates modulo 241. -/
noncomputable def e241x4821 : Entry :=
  ⟨((-240,2745,2340),(-1980,1860,-2385),(3015,1440,-1380)),0,0,142⟩
/-- Rotation entry 4822 in the panel certificates modulo 241. -/
noncomputable def e241x4822 : Entry :=
  ⟨((-1440,2745,-1860),(-3015,-240,1980),(1380,2340,2385)),0,0,144⟩
/-- Rotation entry 4823 in the panel certificates modulo 241. -/
noncomputable def e241x4823 : Entry :=
  ⟨((2385,1860,1980),(-1380,-1440,3015),(-2340,2745,240)),0,0,186⟩
/-- Rotation entry 4824 in the panel certificates modulo 241. -/
noncomputable def e241x4824 : Entry :=
  ⟨((1785,1260,2880),(3060,-1455,-1260),(720,3060,-1785)),0,0,223⟩
/-- Rotation entry 4825 in the panel certificates modulo 241. -/
noncomputable def e241x4825 : Entry :=
  ⟨((-635,3550,-250),(-3250,-475,1510),(-1450,-490,-3275)),2,0,60⟩
/-- Rotation entry 4826 in the panel certificates modulo 241. -/
noncomputable def e241x4826 : Entry :=
  ⟨((1850,-2725,-1490),(-1150,1010,-3275),(2885,2150,-350)),2,0,96⟩
/-- Rotation entry 4827 in the panel certificates modulo 241. -/
noncomputable def e241x4827 : Entry :=
  ⟨((-590,3355,-1210),(1045,-1010,-3310),(3410,890,805)),2,0,111⟩
/-- Rotation entry 4828 in the panel certificates modulo 241. -/
noncomputable def e241x4828 : Entry :=
  ⟨((3110,530,1765),(1835,-1210,-2870),(170,3365,-1310)),2,0,159⟩
/-- Rotation entry 4829 in the panel certificates modulo 241. -/
noncomputable def e241x4829 : Entry :=
  ⟨((2690,-2245,-890),(-155,-1490,3290),(2410,2410,1205)),2,0,187⟩
/-- Rotation entry 4830 in the panel certificates modulo 241. -/
noncomputable def e241x4830 : Entry :=
  ⟨((3129,-540,1728),(-1728,-1920,2529),(540,-3015,-1920)),0,3,167⟩
/-- Rotation entry 4831 in the panel certificates modulo 241. -/
noncomputable def e241x4831 : Entry :=
  ⟨((-910,-2290,-2645),(-3122,1765,-454),(1579,2170,-2422)),2,3,191⟩
/-- Rotation entry 4832 in the panel certificates modulo 241. -/
noncomputable def e241x4832 : Entry :=
  ⟨((-1260,2265,-2520),(-3345,-1260,540),(-540,2520,2535)),0,0,63⟩
/-- Rotation entry 4833 in the panel certificates modulo 241. -/
noncomputable def e241x4833 : Entry := ⟨((720,-1860,-3015),(3540,495,540),(-135,3060,-1920)),0,0,89⟩
/-- Rotation entry 4834 in the panel certificates modulo 241. -/
noncomputable def e241x4834 : Entry :=
  ⟨((-310,-715,-3530),(965,-3430,610),(-3470,-890,485)),2,0,221⟩
/-- Rotation entry 4835 in the panel certificates modulo 241. -/
noncomputable def e241x4835 : Entry := ⟨((190,-5,-3610),(190,3610,5),(-3605,190,-190)),2,0,14⟩
/-- Rotation entry 4836 in the panel certificates modulo 241. -/
noncomputable def e241x4836 : Entry :=
  ⟨((1835,-1210,-2870),(3110,530,1765),(-170,-3365,1310)),2,0,159⟩
/-- Rotation entry 4837 in the panel certificates modulo 241. -/
noncomputable def e241x4837 : Entry :=
  ⟨((-999,2340,-2568),(-3432,-1080,351),(-540,2535,2520)),0,3,60⟩
/-- Rotation entry 4838 in the panel certificates modulo 241. -/
noncomputable def e241x4838 : Entry :=
  ⟨((-2385,1860,-1980),(-1380,1440,3015),(2340,2745,-240)),0,0,73⟩
/-- Rotation entry 4839 in the panel certificates modulo 241. -/
noncomputable def e241x4839 : Entry :=
  ⟨((495,540,-3540),(3060,-1920,135),(-1860,-3015,-720)),0,0,95⟩
/-- Rotation entry 4840 in the panel certificates modulo 241. -/
noncomputable def e241x4840 : Entry :=
  ⟨((2400,-135,-2700),(2700,300,2385),(-135,3600,-300)),0,0,209⟩
/-- Rotation entry 4841 in the panel certificates modulo 241. -/
noncomputable def e241x4841 : Entry :=
  ⟨((155,1490,-3290),(2410,2410,1205),(2690,-2245,-890)),2,0,187⟩
/-- Rotation entry 4842 in the panel certificates modulo 241. -/
noncomputable def e241x4842 : Entry :=
  ⟨((-1080,1185,-3240),(-3135,1080,1440),(1440,3240,705)),0,0,51⟩
/-- Rotation entry 4843 in the panel certificates modulo 241. -/
noncomputable def e241x4843 : Entry :=
  ⟨((-1920,540,-3015),(135,-3540,-720),(3060,495,-1860)),0,0,90⟩
/-- Rotation entry 4844 in the panel certificates modulo 241. -/
noncomputable def e241x4844 : Entry :=
  ⟨((240,2340,-2745),(-1980,2385,1860),(-3015,-1380,-1440)),0,0,135⟩
/-- Rotation entry 4845 in the panel certificates modulo 241. -/
noncomputable def e241x4845 : Entry :=
  ⟨((2770,-2315,-190),(-1765,-2290,2170),(-1510,-1570,-2885)),2,0,9⟩
/-- Rotation entry 4846 in the panel certificates modulo 241. -/
noncomputable def e241x4846 : Entry :=
  ⟨((3290,-1285,-770),(-430,-2590,2485),(-1435,-2170,-2510)),2,0,73⟩
/-- Rotation entry 4847 in the panel certificates modulo 241. -/
noncomputable def e241x4847 : Entry :=
  ⟨((1428,3240,-729),(-729,1080,3372),(-3240,1185,-1080)),0,3,17⟩
/-- Rotation entry 4848 in the panel certificates modulo 241. -/
noncomputable def e241x4848 : Entry :=
  ⟨((1380,2340,2385),(-3276,1455,468),(657,2340,-2676)),0,3,144⟩
/-- Rotation entry 4849 in the panel certificates modulo 241. -/
noncomputable def e241x4849 : Entry :=
  ⟨((1920,540,3015),(2367,-2520,-1056),(1944,2535,-1692)),0,3,177⟩
/-- Rotation entry 4850 in the panel certificates modulo 241. -/
noncomputable def e241x4850 : Entry :=
  ⟨((3600,135,-300),(-159,3600,-288),(-288,-300,-3591)),0,3,203⟩
/-- Rotation entry 4851 in the panel certificates modulo 241. -/
noncomputable def e241x4851 : Entry :=
  ⟨((2340,-240,-2745),(2385,1980,1860),(1380,-3015,1440)),0,0,69⟩
/-- Rotation entry 4852 in the panel certificates modulo 241. -/
noncomputable def e241x4852 : Entry :=
  ⟨((-2385,1380,-2340),(1980,3015,-240),(1860,-1440,-2745)),0,0,71⟩
/-- Rotation entry 4853 in the panel certificates modulo 241. -/
noncomputable def e241x4853 : Entry := ⟨((-135,3060,-1920),(3540,495,540),(720,-1860,-3015)),0,0,89⟩
/-- Rotation entry 4854 in the panel certificates modulo 241. -/
noncomputable def e241x4854 : Entry :=
  ⟨((-1260,-1575,-3000),(-3375,300,1260),(-300,3240,-1575)),0,0,131⟩
/-- Rotation entry 4855 in the panel certificates modulo 241. -/
noncomputable def e241x4855 : Entry :=
  ⟨((-3015,1440,-1380),(-240,-2745,-2340),(1980,1860,-2385)),0,0,143⟩
/-- Rotation entry 4856 in the panel certificates modulo 241. -/
noncomputable def e241x4856 : Entry :=
  ⟨((1785,2880,1260),(3060,-1260,-1455),(-720,1785,-3060)),0,0,220⟩
/-- Rotation entry 4857 in the panel certificates modulo 241. -/
noncomputable def e241x4857 : Entry :=
  ⟨((-2510,-770,-2485),(1435,-3290,-430),(2170,1285,-2590)),2,0,21⟩
/-- Rotation entry 4858 in the panel certificates modulo 241. -/
noncomputable def e241x4858 : Entry := ⟨((110,3410,1195),(-155,-1190,3410),(3610,-155,110)),2,0,72⟩
/-- Rotation entry 4859 in the panel certificates modulo 241. -/
noncomputable def e241x4859 : Entry :=
  ⟨((-1332,1860,-2799),(-2001,1980,2268),(-2700,-2385,-300)),0,3,191⟩
/-- Rotation entry 4860 in the panel certificates modulo 241. -/
noncomputable def e241x4860 : Entry := ⟨((0,0,-3615),(3615,0,0),(0,3615,0)),0,0,0⟩
/-- Rotation entry 4861 in the panel certificates modulo 241. -/
noncomputable def e241x4861 : Entry := ⟨((2892,-2169,0),(0,0,3615),(2169,2892,0)),0,1,0⟩
/-- Rotation entry 4862 in the panel certificates modulo 241. -/
noncomputable def e241x4862 : Entry :=
  ⟨((2520,540,-2535),(-2265,-1260,-2520),(-1260,3345,-540)),0,0,7⟩
/-- Rotation entry 4863 in the panel certificates modulo 241. -/
noncomputable def e241x4863 : Entry := ⟨((540,1920,-3015),(495,-3060,-1860),(3540,135,720)),0,0,170⟩
/-- Rotation entry 4864 in the panel certificates modulo 241. -/
noncomputable def e241x4864 : Entry := ⟨((3540,495,-540),(720,-1860,3015),(-135,3060,1920)),0,0,171⟩
/-- Rotation entry 4865 in the panel certificates modulo 241. -/
noncomputable def e241x4865 : Entry :=
  ⟨((2385,1980,-1860),(1380,-3015,-1440),(2340,-240,2745)),0,0,183⟩
/-- Rotation entry 4866 in the panel certificates modulo 241. -/
noncomputable def e241x4866 : Entry :=
  ⟨((1455,1260,-3060),(3060,-1785,720),(-1260,-2880,-1785)),0,0,212⟩
/-- Rotation entry 4867 in the panel certificates modulo 241. -/
noncomputable def e241x4867 : Entry :=
  ⟨((-225,3600,-240),(-3600,-240,-225),(-240,225,3600)),0,0,241⟩
/-- Rotation entry 4868 in the panel certificates modulo 241. -/
noncomputable def e241x4868 : Entry :=
  ⟨((3190,-590,1595),(-1195,-3190,1210),(1210,-1595,-3010)),2,0,33⟩
/-- Rotation entry 4869 in the panel certificates modulo 241. -/
noncomputable def e241x4869 : Entry :=
  ⟨((2390,-910,-2555),(-2590,245,-2510),(-805,-3490,490)),2,0,86⟩
/-- Rotation entry 4870 in the panel certificates modulo 241. -/
noncomputable def e241x4870 : Entry :=
  ⟨((2165,1070,-2690),(-2830,1490,-1685),(-610,-3115,-1730)),2,0,120⟩
/-- Rotation entry 4871 in the panel certificates modulo 241. -/
noncomputable def e241x4871 : Entry :=
  ⟨((1510,1765,-2770),(-2885,2170,-190),(1570,2290,2315)),2,0,126⟩
/-- Rotation entry 4872 in the panel certificates modulo 241. -/
noncomputable def e241x4872 : Entry :=
  ⟨((2330,2690,-635),(-2590,1835,-1730),(-965,1570,3110)),2,0,169⟩
/-- Rotation entry 4873 in the panel certificates modulo 241. -/
noncomputable def e241x4873 : Entry := ⟨((3490,-245,-910),(490,-2510,2555),(805,2590,2390)),2,0,201⟩
/-- Rotation entry 4874 in the panel certificates modulo 241. -/
noncomputable def e241x4874 : Entry :=
  ⟨((2590,2395,-790),(2155,-2690,-1090),(1310,-310,3355)),2,0,206⟩
/-- Rotation entry 4875 in the panel certificates modulo 241. -/
noncomputable def e241x4875 : Entry :=
  ⟨((2690,-2395,310),(-1090,-790,3355),(2155,2590,1310)),2,0,216⟩
/-- Rotation entry 4876 in the panel certificates modulo 241. -/
noncomputable def e241x4876 : Entry :=
  ⟨((3355,1090,-790),(310,-2690,-2395),(-1310,2155,-2590)),2,0,218⟩
/-- Rotation entry 4877 in the panel certificates modulo 241. -/
noncomputable def e241x4877 : Entry :=
  ⟨((2155,-1310,-2590),(-1090,-3355,790),(-2690,310,-2395)),2,0,227⟩
/-- Rotation entry 4878 in the panel certificates modulo 241. -/
noncomputable def e241x4878 : Entry :=
  ⟨((2367,1920,1944),(-1056,3015,-1692),(2520,-540,-2535)),0,3,9⟩
/-- Rotation entry 4879 in the panel certificates modulo 241. -/
noncomputable def e241x4879 : Entry :=
  ⟨((-1644,-1575,-2808),(-1080,3240,-1185),(3033,300,-1944)),0,3,56⟩
/-- Rotation entry 4880 in the panel certificates modulo 241. -/
noncomputable def e241x4880 : Entry :=
  ⟨((504,2265,-2772),(-3000,-1260,-1575),(1953,-2520,-1704)),0,3,78⟩
/-- Rotation entry 4881 in the panel certificates modulo 241. -/
noncomputable def e241x4881 : Entry :=
  ⟨((720,1860,3015),(-2016,2745,-1212),(2913,1440,-1584)),0,3,84⟩
/-- Rotation entry 4882 in the panel certificates modulo 241. -/
noncomputable def e241x4882 : Entry :=
  ⟨((2799,-300,2268),(-1332,2700,2001),(1860,2385,-1980)),0,3,157⟩
/-- Rotation entry 4883 in the panel certificates modulo 241. -/
noncomputable def e241x4883 : Entry :=
  ⟨((-288,-300,-3591),(159,-3600,288),(-3600,-135,300)),0,3,203⟩
/-- Rotation entry 4884 in the panel certificates modulo 241. -/
noncomputable def e241x4884 : Entry :=
  ⟨((3211,1150,-1198),(-1402,3275,-614),(890,1010,3355)),2,3,54⟩
/-- Rotation entry 4885 in the panel certificates modulo 241. -/
noncomputable def e241x4885 : Entry :=
  ⟨((2302,2290,1589),(1114,-2645,2198),(-2555,910,2390)),2,3,167⟩
/-- Rotation entry 4886 in the panel certificates modulo 241. -/
noncomputable def e241x4886 : Entry := ⟨((0,2892,-2169),(0,-2169,-2892),(-3615,0,0)),0,5,0⟩
/-- Rotation entry 4887 in the panel certificates modulo 241. -/
noncomputable def e241x4887 : Entry := ⟨((-482,2410,2651),(1205,-2410,2410),(3374,1205,-482)),2,3,0⟩
/-- Rotation entry 4888 in the panel certificates modulo 241. -/
noncomputable def e241x4888 : Entry :=
  ⟨((1630,1435,-2890),(-485,3310,1370),(-3190,230,-1685)),2,0,131⟩
/-- Rotation entry 4889 in the panel certificates modulo 241. -/
noncomputable def e241x4889 : Entry :=
  ⟨((3240,-1185,1080),(-729,1080,3372),(-1428,-3240,729)),0,3,17⟩
/-- Rotation entry 4890 in the panel certificates modulo 241. -/
noncomputable def e241x4890 : Entry :=
  ⟨((-910,-2290,-2645),(3122,-1765,454),(1579,2170,-2422)),2,3,191⟩
/-- Rotation entry 4891 in the panel certificates modulo 241. -/
noncomputable def e241x4891 : Entry :=
  ⟨((-2265,2520,-1260),(-1260,540,3345),(2520,2535,540)),0,0,11⟩
/-- Rotation entry 4892 in the panel certificates modulo 241. -/
noncomputable def e241x4892 : Entry :=
  ⟨((1185,3240,-1080),(-3240,705,-1440),(1080,-1440,-3135)),0,0,31⟩
/-- Rotation entry 4893 in the panel certificates modulo 241. -/
noncomputable def e241x4893 : Entry := ⟨((3600,300,-135),(-135,2700,2400),(300,-2385,2700)),0,0,189⟩
/-- Rotation entry 4894 in the panel certificates modulo 241. -/
noncomputable def e241x4894 : Entry :=
  ⟨((-1455,3060,1260),(-3060,-720,-1785),(1260,1785,-2880)),0,0,214⟩
/-- Rotation entry 4895 in the panel certificates modulo 241. -/
noncomputable def e241x4895 : Entry :=
  ⟨((-1930,635,-2990),(-1010,-3470,-85),(2885,-790,-2030)),2,0,81⟩
/-- Rotation entry 4896 in the panel certificates modulo 241. -/
noncomputable def e241x4896 : Entry := ⟨((3470,890,-485),(-310,-715,-3530),(965,-3430,610)),2,0,221⟩
/-- Rotation entry 4897 in the panel certificates modulo 241. -/
noncomputable def e241x4897 : Entry := ⟨((3591,300,-288),(300,-135,3600),(288,-3600,-159)),0,3,195⟩
/-- Rotation entry 4898 in the panel certificates modulo 241. -/
noncomputable def e241x4898 : Entry := ⟨((1387,3310,434),(-566,-230,3563),(-3290,1435,-430)),2,3,56⟩
/-- Rotation entry 4899 in the panel certificates modulo 241. -/
noncomputable def e241x4899 : Entry :=
  ⟨((-135,1920,-3060),(-720,-3015,-1860),(-3540,540,495)),0,0,174⟩
/-- Rotation entry 4900 in the panel certificates modulo 241. -/
noncomputable def e241x4900 : Entry := ⟨((475,3250,-1510),(490,1450,3275),(-3550,635,250)),2,0,40⟩
/-- Rotation entry 4901 in the panel certificates modulo 241. -/
noncomputable def e241x4901 : Entry :=
  ⟨((170,3365,-1310),(1835,-1210,-2870),(3110,530,1765)),2,0,159⟩
/-- Rotation entry 4902 in the panel certificates modulo 241. -/
noncomputable def e241x4902 : Entry :=
  ⟨((2352,2520,1089),(1260,-2265,2520),(-2439,1260,2352)),0,3,63⟩
/-- Rotation entry 4903 in the panel certificates modulo 241. -/
noncomputable def e241x4903 : Entry := ⟨((2410,2410,1205),(-2410,2651,-482),(1205,482,-3374)),2,5,0⟩
/-- Rotation entry 4904 in the panel certificates modulo 241. -/
noncomputable def e241x4904 : Entry :=
  ⟨((2410,2651,-482),(-2410,2410,1205),(-1205,482,-3374)),3,5,0⟩
/-- Rotation entry 4905 in the panel certificates modulo 241. -/
noncomputable def e241x4905 : Entry :=
  ⟨((2410,1205,-2410),(-2410,-482,-2651),(-1205,3374,482)),4,5,0⟩
/-- Rotation entry 4906 in the panel certificates modulo 241. -/
noncomputable def e241x4906 : Entry := ⟨((-3615,0,0),(0,-3615,0),(0,0,3615)),0,0,0⟩
/-- Rotation entry 4907 in the panel certificates modulo 241. -/
noncomputable def e241x4907 : Entry :=
  ⟨((1205,-2410,-2410),(2410,2410,-1205),(-2410,1205,-2410)),1,0,0⟩
/-- Rotation entry 4908 in the panel certificates modulo 241. -/
noncomputable def e241x4908 : Entry :=
  ⟨((-2410,1205,2410),(1205,-2410,2410),(-2410,-2410,-1205)),2,0,0⟩
/-- Rotation entry 4909 in the panel certificates modulo 241. -/
noncomputable def e241x4909 : Entry :=
  ⟨((-2410,2410,-1205),(-2410,-1205,2410),(-1205,-2410,-2410)),4,0,0⟩
/-- Rotation entry 4910 in the panel certificates modulo 241. -/
noncomputable def e241x4910 : Entry := ⟨((-2892,0,2169),(0,3615,0),(-2169,0,-2892)),0,2,0⟩
/-- Rotation entry 4911 in the panel certificates modulo 241. -/
noncomputable def e241x4911 : Entry := ⟨((-2169,2892,0),(0,0,-3615),(-2892,-2169,0)),0,4,0⟩
/-- Rotation entry 4912 in the panel certificates modulo 241. -/
noncomputable def e241x4912 : Entry := ⟨((-3615,0,0),(0,2169,-2892),(0,2892,2169)),0,6,0⟩
/-- Rotation entry 4913 in the panel certificates modulo 241. -/
noncomputable def e241x4913 : Entry :=
  ⟨((-482,1205,-3374),(2410,-2410,-1205),(-2651,-2410,-482)),3,3,0⟩
/-- Rotation entry 4914 in the panel certificates modulo 241. -/
noncomputable def e241x4914 : Entry := ⟨((1800,-3135,0),(0,0,-3615),(-3135,-1800,0)),0,0,1⟩
/-- Rotation entry 4915 in the panel certificates modulo 241. -/
noncomputable def e241x4915 : Entry := ⟨((-3135,0,-1800),(1800,0,-3135),(0,3615,0)),0,0,2⟩
/-- Rotation entry 4916 in the panel certificates modulo 241. -/
noncomputable def e241x4916 : Entry := ⟨((-1800,0,-3135),(0,-3615,0),(-3135,0,1800)),0,0,3⟩
/-- Rotation entry 4917 in the panel certificates modulo 241. -/
noncomputable def e241x4917 : Entry := ⟨((-1800,-3135,0),(3135,-1800,0),(0,0,3615)),0,0,4⟩
/-- Rotation entry 4918 in the panel certificates modulo 241. -/
noncomputable def e241x4918 : Entry :=
  ⟨((-2265,-2520,-1260),(1260,540,-3345),(-2520,2535,-540)),0,0,5⟩
/-- Rotation entry 4919 in the panel certificates modulo 241. -/
noncomputable def e241x4919 : Entry :=
  ⟨((-2520,2535,540),(-1260,-540,-3345),(-2265,-2520,1260)),0,0,6⟩
/-- Rotation entry 4920 in the panel certificates modulo 241. -/
noncomputable def e241x4920 : Entry :=
  ⟨((-2265,-1260,-2520),(2520,540,-2535),(1260,-3345,540)),0,0,7⟩
/-- Rotation entry 4921 in the panel certificates modulo 241. -/
noncomputable def e241x4921 : Entry :=
  ⟨((-1260,-3345,-540),(2265,-1260,2520),(-2520,540,2535)),0,0,9⟩
/-- Rotation entry 4922 in the panel certificates modulo 241. -/
noncomputable def e241x4922 : Entry :=
  ⟨((-1260,-3345,540),(2265,-1260,-2520),(2520,-540,2535)),0,0,10⟩
/-- Rotation entry 4923 in the panel certificates modulo 241. -/
noncomputable def e241x4923 : Entry :=
  ⟨((-1260,540,3345),(-2265,2520,-1260),(-2520,-2535,-540)),0,0,11⟩
/-- Rotation entry 4924 in the panel certificates modulo 241. -/
noncomputable def e241x4924 : Entry :=
  ⟨((-2265,2520,1260),(2520,2535,-540),(-1260,540,-3345)),0,0,12⟩
/-- Rotation entry 4925 in the panel certificates modulo 241. -/
noncomputable def e241x4925 : Entry :=
  ⟨((-1455,-2340,2340),(-2340,2535,1080),(-2340,-1080,-2535)),0,0,14⟩
/-- Rotation entry 4926 in the panel certificates modulo 241. -/
noncomputable def e241x4926 : Entry :=
  ⟨((-2340,-2535,-1080),(-2340,1080,2535),(1455,-2340,2340)),0,0,15⟩
/-- Rotation entry 4927 in the panel certificates modulo 241. -/
noncomputable def e241x4927 : Entry :=
  ⟨((-3240,1185,1080),(-705,-3240,1440),(-1440,-1080,-3135)),0,0,18⟩
/-- Rotation entry 4928 in the panel certificates modulo 241. -/
noncomputable def e241x4928 : Entry :=
  ⟨((-3240,-1080,1185),(705,1440,3240),(1440,-3135,1080)),0,0,19⟩
/-- Rotation entry 4929 in the panel certificates modulo 241. -/
noncomputable def e241x4929 : Entry :=
  ⟨((-1440,3135,1080),(-705,-1440,3240),(-3240,-1080,-1185)),0,0,20⟩
/-- Rotation entry 4930 in the panel certificates modulo 241. -/
noncomputable def e241x4930 : Entry :=
  ⟨((-3240,1080,-1185),(1440,3135,-1080),(-705,1440,3240)),0,0,22⟩
/-- Rotation entry 4931 in the panel certificates modulo 241. -/
noncomputable def e241x4931 : Entry :=
  ⟨((-1440,1080,3135),(705,-3240,1440),(-3240,-1185,-1080)),0,0,23⟩
/-- Rotation entry 4932 in the panel certificates modulo 241. -/
noncomputable def e241x4932 : Entry :=
  ⟨((-3240,-1185,1080),(705,-3240,-1440),(-1440,1080,-3135)),0,0,24⟩
/-- Rotation entry 4933 in the panel certificates modulo 241. -/
noncomputable def e241x4933 : Entry :=
  ⟨((-1080,-1440,3135),(-1185,3240,1080),(-3240,-705,-1440)),0,0,25⟩
/-- Rotation entry 4934 in the panel certificates modulo 241. -/
noncomputable def e241x4934 : Entry :=
  ⟨((-1080,-1440,-3135),(3240,705,-1440),(-1185,3240,-1080)),0,0,26⟩
/-- Rotation entry 4935 in the panel certificates modulo 241. -/
noncomputable def e241x4935 : Entry :=
  ⟨((-3240,-1440,-705),(-1185,1080,3240),(1080,-3135,1440)),0,0,27⟩
/-- Rotation entry 4936 in the panel certificates modulo 241. -/
noncomputable def e241x4936 : Entry :=
  ⟨((1080,-3135,-1440),(1185,-1080,3240),(-3240,-1440,705)),0,0,28⟩
/-- Rotation entry 4937 in the panel certificates modulo 241. -/
noncomputable def e241x4937 : Entry :=
  ⟨((-1185,-1080,-3240),(3240,-1440,-705),(-1080,-3135,1440)),0,0,30⟩
/-- Rotation entry 4938 in the panel certificates modulo 241. -/
noncomputable def e241x4938 : Entry :=
  ⟨((-3240,705,-1440),(1185,3240,-1080),(-1080,1440,3135)),0,0,31⟩
/-- Rotation entry 4939 in the panel certificates modulo 241. -/
noncomputable def e241x4939 : Entry :=
  ⟨((-1185,-3240,-1080),(-1080,1440,-3135),(-3240,705,1440)),0,0,32⟩
/-- Rotation entry 4940 in the panel certificates modulo 241. -/
noncomputable def e241x4940 : Entry :=
  ⟨((-2520,-2265,-1260),(-540,-1260,3345),(2535,-2520,-540)),0,0,33⟩
/-- Rotation entry 4941 in the panel certificates modulo 241. -/
noncomputable def e241x4941 : Entry :=
  ⟨((-2535,2520,-540),(2520,2265,-1260),(540,1260,3345)),0,0,34⟩
/-- Rotation entry 4942 in the panel certificates modulo 241. -/
noncomputable def e241x4942 : Entry :=
  ⟨((-2340,-1455,-2340),(2535,-2340,-1080),(-1080,-2340,2535)),0,0,35⟩
/-- Rotation entry 4943 in the panel certificates modulo 241. -/
noncomputable def e241x4943 : Entry :=
  ⟨((-2340,-1455,2340),(1080,2340,2535),(2535,-2340,1080)),0,0,36⟩
/-- Rotation entry 4944 in the panel certificates modulo 241. -/
noncomputable def e241x4944 : Entry :=
  ⟨((-2535,1080,-2340),(2340,2340,-1455),(-1080,2535,2340)),0,0,38⟩
/-- Rotation entry 4945 in the panel certificates modulo 241. -/
noncomputable def e241x4945 : Entry :=
  ⟨((-2520,-1260,-2265),(2535,-540,-2520),(540,-3345,1260)),0,0,39⟩
/-- Rotation entry 4946 in the panel certificates modulo 241. -/
noncomputable def e241x4946 : Entry :=
  ⟨((-2520,1260,-2265),(-2535,-540,2520),(-540,-3345,-1260)),0,0,41⟩
/-- Rotation entry 4947 in the panel certificates modulo 241. -/
noncomputable def e241x4947 : Entry :=
  ⟨((-2535,-540,-2520),(540,3345,-1260),(-2520,1260,2265)),0,0,42⟩
/-- Rotation entry 4948 in the panel certificates modulo 241. -/
noncomputable def e241x4948 : Entry :=
  ⟨((-2535,-1080,2340),(1080,2535,2340),(2340,-2340,1455)),0,0,43⟩
/-- Rotation entry 4949 in the panel certificates modulo 241. -/
noncomputable def e241x4949 : Entry :=
  ⟨((-2340,1455,-2340),(2535,2340,-1080),(1080,-2340,-2535)),0,0,45⟩
/-- Rotation entry 4950 in the panel certificates modulo 241. -/
noncomputable def e241x4950 : Entry :=
  ⟨((-2535,-2340,-1080),(-2340,1455,2340),(1080,-2340,2535)),0,0,46⟩
/-- Rotation entry 4951 in the panel certificates modulo 241. -/
noncomputable def e241x4951 : Entry :=
  ⟨((-2535,-2520,540),(-540,1260,3345),(2520,-2265,1260)),0,0,47⟩
/-- Rotation entry 4952 in the panel certificates modulo 241. -/
noncomputable def e241x4952 : Entry :=
  ⟨((-2535,-2520,-540),(2520,-2265,-1260),(-540,1260,-3345)),0,0,48⟩
/-- Rotation entry 4953 in the panel certificates modulo 241. -/
noncomputable def e241x4953 : Entry :=
  ⟨((-1440,-705,-3240),(1080,3240,-1185),(3135,-1440,-1080)),0,0,49⟩
/-- Rotation entry 4954 in the panel certificates modulo 241. -/
noncomputable def e241x4954 : Entry :=
  ⟨((-3135,1080,1440),(-1080,1185,-3240),(-1440,-3240,-705)),0,0,51⟩
/-- Rotation entry 4955 in the panel certificates modulo 241. -/
noncomputable def e241x4955 : Entry :=
  ⟨((-3135,-1080,1440),(1080,1185,3240),(-1440,3240,-705)),0,0,53⟩
/-- Rotation entry 4956 in the panel certificates modulo 241. -/
noncomputable def e241x4956 : Entry :=
  ⟨((-1080,-1185,3240),(-1440,3240,705),(-3135,-1080,-1440)),0,0,54⟩
/-- Rotation entry 4957 in the panel certificates modulo 241. -/
noncomputable def e241x4957 : Entry :=
  ⟨((-3135,-1440,1080),(1080,-3240,-1185),(1440,-705,3240)),0,0,55⟩
/-- Rotation entry 4958 in the panel certificates modulo 241. -/
noncomputable def e241x4958 : Entry :=
  ⟨((-3345,1260,540),(1260,2265,2520),(-540,-2520,2535)),0,0,57⟩
/-- Rotation entry 4959 in the panel certificates modulo 241. -/
noncomputable def e241x4959 : Entry :=
  ⟨((-1260,-2265,2520),(540,2520,2535),(-3345,1260,-540)),0,0,58⟩
/-- Rotation entry 4960 in the panel certificates modulo 241. -/
noncomputable def e241x4960 : Entry :=
  ⟨((-1260,-2520,-2265),(-540,2535,-2520),(3345,-540,-1260)),0,0,59⟩
/-- Rotation entry 4961 in the panel certificates modulo 241. -/
noncomputable def e241x4961 : Entry :=
  ⟨((-3345,540,-1260),(-540,2535,2520),(-1260,-2520,2265)),0,0,60⟩
/-- Rotation entry 4962 in the panel certificates modulo 241. -/
noncomputable def e241x4962 : Entry :=
  ⟨((-1260,2520,-2265),(3345,540,-1260),(-540,-2535,-2520)),0,0,61⟩
/-- Rotation entry 4963 in the panel certificates modulo 241. -/
noncomputable def e241x4963 : Entry :=
  ⟨((-540,-2535,2520),(1260,-2520,-2265),(-3345,-540,-1260)),0,0,62⟩
/-- Rotation entry 4964 in the panel certificates modulo 241. -/
noncomputable def e241x4964 : Entry :=
  ⟨((-3345,-1260,540),(-540,2520,2535),(1260,-2265,2520)),0,0,63⟩
/-- Rotation entry 4965 in the panel certificates modulo 241. -/
noncomputable def e241x4965 : Entry :=
  ⟨((-3345,-1260,-540),(-1260,2265,2520),(-540,2520,-2535)),0,0,64⟩
/-- Rotation entry 4966 in the panel certificates modulo 241. -/
noncomputable def e241x4966 : Entry := ⟨((-3615,0,0),(0,-1800,3135),(0,3135,1800)),0,0,65⟩
/-- Rotation entry 4967 in the panel certificates modulo 241. -/
noncomputable def e241x4967 : Entry :=
  ⟨((-2340,2745,-240),(-2385,-1860,1980),(-1380,-1440,-3015)),0,0,68⟩
/-- Rotation entry 4968 in the panel certificates modulo 241. -/
noncomputable def e241x4968 : Entry :=
  ⟨((-1980,3015,-240),(-2385,-1380,2340),(-1860,-1440,-2745)),0,0,70⟩
/-- Rotation entry 4969 in the panel certificates modulo 241. -/
noncomputable def e241x4969 : Entry :=
  ⟨((-2385,1980,1860),(2340,240,2745),(-1380,-3015,1440)),0,0,72⟩
/-- Rotation entry 4970 in the panel certificates modulo 241. -/
noncomputable def e241x4970 : Entry :=
  ⟨((-2340,-2745,240),(2385,-1860,1980),(1380,-1440,-3015)),0,0,73⟩
/-- Rotation entry 4971 in the panel certificates modulo 241. -/
noncomputable def e241x4971 : Entry :=
  ⟨((-300,-1260,-3375),(-3240,1575,-300),(-1575,-3000,1260)),0,0,76⟩
/-- Rotation entry 4972 in the panel certificates modulo 241. -/
noncomputable def e241x4972 : Entry :=
  ⟨((-1575,-1260,-3000),(3240,-300,-1575),(-300,3375,-1260)),0,0,77⟩
/-- Rotation entry 4973 in the panel certificates modulo 241. -/
noncomputable def e241x4973 : Entry :=
  ⟨((-1575,1260,3000),(-300,-3375,1260),(-3240,-300,-1575)),0,0,80⟩
/-- Rotation entry 4974 in the panel certificates modulo 241. -/
noncomputable def e241x4974 : Entry :=
  ⟨((-3240,-1575,300),(1575,-3000,1260),(-300,1260,3375)),0,0,81⟩
/-- Rotation entry 4975 in the panel certificates modulo 241. -/
noncomputable def e241x4975 : Entry :=
  ⟨((-3000,-1575,1260),(-1575,3240,300),(1260,300,3375)),0,0,82⟩
/-- Rotation entry 4976 in the panel certificates modulo 241. -/
noncomputable def e241x4976 : Entry :=
  ⟨((-3060,495,-1860),(-1920,-540,3015),(-135,-3540,-720)),0,0,83⟩
/-- Rotation entry 4977 in the panel certificates modulo 241. -/
noncomputable def e241x4977 : Entry :=
  ⟨((-135,-3060,1920),(-3540,495,540),(-720,-1860,-3015)),0,0,84⟩
/-- Rotation entry 4978 in the panel certificates modulo 241. -/
noncomputable def e241x4978 : Entry := ⟨((-3540,-540,495),(135,1920,3060),(720,-3015,1860)),0,0,85⟩
/-- Rotation entry 4979 in the panel certificates modulo 241. -/
noncomputable def e241x4979 : Entry :=
  ⟨((-1920,3015,540),(-135,-720,3540),(-3060,-1860,-495)),0,0,86⟩
/-- Rotation entry 4980 in the panel certificates modulo 241. -/
noncomputable def e241x4980 : Entry := ⟨((-3060,1860,495),(1920,3015,540),(135,-720,3540)),0,0,87⟩
/-- Rotation entry 4981 in the panel certificates modulo 241. -/
noncomputable def e241x4981 : Entry :=
  ⟨((135,-3540,-720),(-1920,540,-3015),(-3060,-495,1860)),0,0,90⟩
/-- Rotation entry 4982 in the panel certificates modulo 241. -/
noncomputable def e241x4982 : Entry :=
  ⟨((-3060,-135,-1920),(-495,3540,540),(-1860,-720,3015)),0,0,91⟩
/-- Rotation entry 4983 in the panel certificates modulo 241. -/
noncomputable def e241x4983 : Entry :=
  ⟨((-3540,-720,-135),(-495,1860,3060),(540,-3015,1920)),0,0,93⟩
/-- Rotation entry 4984 in the panel certificates modulo 241. -/
noncomputable def e241x4984 : Entry := ⟨((-495,540,-3540),(3060,1920,-135),(-1860,3015,720)),0,0,94⟩
/-- Rotation entry 4985 in the panel certificates modulo 241. -/
noncomputable def e241x4985 : Entry := ⟨((-3540,720,135),(495,1860,3060),(540,3015,-1920)),0,0,96⟩
/-- Rotation entry 4986 in the panel certificates modulo 241. -/
noncomputable def e241x4986 : Entry :=
  ⟨((-495,-3060,1860),(3540,-135,720),(540,-1920,-3015)),0,0,97⟩
/-- Rotation entry 4987 in the panel certificates modulo 241. -/
noncomputable def e241x4987 : Entry := ⟨((-3060,135,1920),(1860,-720,3015),(495,3540,540)),0,0,98⟩
/-- Rotation entry 4988 in the panel certificates modulo 241. -/
noncomputable def e241x4988 : Entry :=
  ⟨((-3000,-1260,1575),(-1260,3375,300),(1575,300,3240)),0,0,100⟩
/-- Rotation entry 4989 in the panel certificates modulo 241. -/
noncomputable def e241x4989 : Entry :=
  ⟨((-1260,-3375,-300),(3000,-1260,1575),(1575,-300,-3240)),0,0,101⟩
/-- Rotation entry 4990 in the panel certificates modulo 241. -/
noncomputable def e241x4990 : Entry :=
  ⟨((-1575,-3240,300),(1260,-300,3375),(3000,-1575,-1260)),0,0,102⟩
/-- Rotation entry 4991 in the panel certificates modulo 241. -/
noncomputable def e241x4991 : Entry :=
  ⟨((-2745,2340,-240),(1440,1380,-3015),(1860,2385,1980)),0,0,103⟩
/-- Rotation entry 4992 in the panel certificates modulo 241. -/
noncomputable def e241x4992 : Entry :=
  ⟨((-2340,-1380,-2385),(240,3015,-1980),(2745,-1440,-1860)),0,0,105⟩
/-- Rotation entry 4993 in the panel certificates modulo 241. -/
noncomputable def e241x4993 : Entry :=
  ⟨((-1440,-3015,-1380),(2745,-240,-2340),(1860,-1980,2385)),0,0,107⟩
/-- Rotation entry 4994 in the panel certificates modulo 241. -/
noncomputable def e241x4994 : Entry :=
  ⟨((-2340,1380,2385),(240,-3015,1980),(-2745,-1440,-1860)),0,0,108⟩
/-- Rotation entry 4995 in the panel certificates modulo 241. -/
noncomputable def e241x4995 : Entry :=
  ⟨((-2745,-1860,1440),(240,1980,3015),(2340,-2385,1380)),0,0,109⟩
/-- Rotation entry 4996 in the panel certificates modulo 241. -/
noncomputable def e241x4996 : Entry :=
  ⟨((1860,-2385,-1980),(-1440,1380,-3015),(-2745,-2340,240)),0,0,110⟩
/-- Rotation entry 4997 in the panel certificates modulo 241. -/
noncomputable def e241x4997 : Entry :=
  ⟨((-1380,-2385,-2340),(-1440,-1860,2745),(-3015,1980,-240)),0,0,111⟩
/-- Rotation entry 4998 in the panel certificates modulo 241. -/
noncomputable def e241x4998 : Entry :=
  ⟨((-3015,1920,540),(-720,-135,-3540),(-1860,-3060,495)),0,0,113⟩
/-- Rotation entry 4999 in the panel certificates modulo 241. -/
noncomputable def e241x4999 : Entry :=
  ⟨((-3015,720,-1860),(-1920,-135,3060),(-540,-3540,-495)),0,0,114⟩
/-- Rotation entry 5000 in the panel certificates modulo 241. -/
noncomputable def e241x5000 : Entry :=
  ⟨((-1920,-3060,-135),(3015,-1860,-720),(-540,495,-3540)),0,0,115⟩
/-- Rotation entry 5001 in the panel certificates modulo 241. -/
noncomputable def e241x5001 : Entry :=
  ⟨((-720,-3540,135),(3015,-540,1920),(-1860,495,3060)),0,0,116⟩
/-- Rotation entry 5002 in the panel certificates modulo 241. -/
noncomputable def e241x5002 : Entry :=
  ⟨((1440,-2745,-1860),(1380,2340,-2385),(-3015,-240,-1980)),0,0,118⟩
/-- Rotation entry 5003 in the panel certificates modulo 241. -/
noncomputable def e241x5003 : Entry :=
  ⟨((-1440,-2745,-1860),(3015,-240,-1980),(-1380,2340,-2385)),0,0,119⟩
/-- Rotation entry 5004 in the panel certificates modulo 241. -/
noncomputable def e241x5004 : Entry :=
  ⟨((-1980,1860,2385),(240,-2745,2340),(-3015,-1440,-1380)),0,0,120⟩
/-- Rotation entry 5005 in the panel certificates modulo 241. -/
noncomputable def e241x5005 : Entry :=
  ⟨((-3015,-1860,-720),(-540,-495,3540),(-1920,3060,135)),0,0,122⟩
/-- Rotation entry 5006 in the panel certificates modulo 241. -/
noncomputable def e241x5006 : Entry :=
  ⟨((-3015,-720,1860),(1920,-135,3060),(-540,3540,495)),0,0,123⟩
/-- Rotation entry 5007 in the panel certificates modulo 241. -/
noncomputable def e241x5007 : Entry :=
  ⟨((-3015,-1380,1440),(240,2340,2745),(1980,-2385,1860)),0,0,125⟩
/-- Rotation entry 5008 in the panel certificates modulo 241. -/
noncomputable def e241x5008 : Entry :=
  ⟨((-3015,-1980,240),(1380,-2385,-2340),(-1440,1860,-2745)),0,0,126⟩
/-- Rotation entry 5009 in the panel certificates modulo 241. -/
noncomputable def e241x5009 : Entry :=
  ⟨((-3375,300,-1260),(-300,3240,1575),(-1260,-1575,3000)),0,0,128⟩
/-- Rotation entry 5010 in the panel certificates modulo 241. -/
noncomputable def e241x5010 : Entry :=
  ⟨((-3375,1260,300),(1260,3000,1575),(-300,-1575,3240)),0,0,129⟩
/-- Rotation entry 5011 in the panel certificates modulo 241. -/
noncomputable def e241x5011 : Entry :=
  ⟨((-3375,-300,-1260),(300,3240,-1575),(1260,-1575,-3000)),0,0,130⟩
/-- Rotation entry 5012 in the panel certificates modulo 241. -/
noncomputable def e241x5012 : Entry :=
  ⟨((-3375,-1260,-300),(300,-1575,3240),(-1260,3000,1575)),0,0,132⟩
/-- Rotation entry 5013 in the panel certificates modulo 241. -/
noncomputable def e241x5013 : Entry :=
  ⟨((-1260,1575,-3000),(3375,300,-1260),(-300,-3240,-1575)),0,0,133⟩
/-- Rotation entry 5014 in the panel certificates modulo 241. -/
noncomputable def e241x5014 : Entry :=
  ⟨((240,2340,-2745),(1980,-2385,-1860),(-3015,-1380,-1440)),0,0,135⟩
/-- Rotation entry 5015 in the panel certificates modulo 241. -/
noncomputable def e241x5015 : Entry :=
  ⟨((-3015,-1980,-240),(-1440,1860,2745),(1380,-2385,2340)),0,0,136⟩
/-- Rotation entry 5016 in the panel certificates modulo 241. -/
noncomputable def e241x5016 : Entry :=
  ⟨((-720,135,-3540),(-1860,3060,495),(-3015,-1920,540)),0,0,138⟩
/-- Rotation entry 5017 in the panel certificates modulo 241. -/
noncomputable def e241x5017 : Entry :=
  ⟨((-1860,-495,3060),(3015,540,1920),(720,-3540,-135)),0,0,139⟩
/-- Rotation entry 5018 in the panel certificates modulo 241. -/
noncomputable def e241x5018 : Entry :=
  ⟨((-540,-495,-3540),(3015,1860,-720),(-1920,3060,-135)),0,0,140⟩
/-- Rotation entry 5019 in the panel certificates modulo 241. -/
noncomputable def e241x5019 : Entry :=
  ⟨((-1440,-2745,1860),(1380,-2340,-2385),(-3015,240,-1980)),0,0,141⟩
/-- Rotation entry 5020 in the panel certificates modulo 241. -/
noncomputable def e241x5020 : Entry :=
  ⟨((-3015,-1440,1380),(-240,2745,2340),(-1980,1860,-2385)),0,0,142⟩
/-- Rotation entry 5021 in the panel certificates modulo 241. -/
noncomputable def e241x5021 : Entry :=
  ⟨((-3015,-240,1980),(-1440,2745,-1860),(-1380,-2340,-2385)),0,0,144⟩
/-- Rotation entry 5022 in the panel certificates modulo 241. -/
noncomputable def e241x5022 : Entry :=
  ⟨((-3015,1860,-720),(1920,3060,-135),(540,-495,-3540)),0,0,145⟩
/-- Rotation entry 5023 in the panel certificates modulo 241. -/
noncomputable def e241x5023 : Entry :=
  ⟨((-3015,540,1920),(1860,-495,3060),(-720,-3540,-135)),0,0,146⟩
/-- Rotation entry 5024 in the panel certificates modulo 241. -/
noncomputable def e241x5024 : Entry := ⟨((-3015,1920,-540),(1860,3060,495),(720,135,-3540)),0,0,147⟩
/-- Rotation entry 5025 in the panel certificates modulo 241. -/
noncomputable def e241x5025 : Entry :=
  ⟨((-540,-3540,495),(3015,-720,-1860),(1920,135,3060)),0,0,148⟩
/-- Rotation entry 5026 in the panel certificates modulo 241. -/
noncomputable def e241x5026 : Entry :=
  ⟨((-1380,-2385,2340),(1440,1860,2745),(-3015,1980,240)),0,0,149⟩
/-- Rotation entry 5027 in the panel certificates modulo 241. -/
noncomputable def e241x5027 : Entry :=
  ⟨((240,-2340,2745),(3015,-1380,-1440),(-1980,-2385,-1860)),0,0,150⟩
/-- Rotation entry 5028 in the panel certificates modulo 241. -/
noncomputable def e241x5028 : Entry :=
  ⟨((-2745,-1860,-1440),(240,1980,-3015),(-2340,2385,1380)),0,0,151⟩
/-- Rotation entry 5029 in the panel certificates modulo 241. -/
noncomputable def e241x5029 : Entry :=
  ⟨((-2745,-2340,-240),(-1440,1380,3015),(1860,-2385,1980)),0,0,152⟩
/-- Rotation entry 5030 in the panel certificates modulo 241. -/
noncomputable def e241x5030 : Entry :=
  ⟨((-2745,-1440,1860),(2340,-1380,2385),(240,-3015,-1980)),0,0,154⟩
/-- Rotation entry 5031 in the panel certificates modulo 241. -/
noncomputable def e241x5031 : Entry :=
  ⟨((-240,-3015,-1980),(2745,-1440,1860),(-2340,-1380,2385)),0,0,155⟩
/-- Rotation entry 5032 in the panel certificates modulo 241. -/
noncomputable def e241x5032 : Entry :=
  ⟨((-2745,-240,2340),(1860,1980,2385),(-1440,3015,-1380)),0,0,156⟩
/-- Rotation entry 5033 in the panel certificates modulo 241. -/
noncomputable def e241x5033 : Entry :=
  ⟨((-1860,-2385,1980),(2745,-2340,-240),(-1440,-1380,-3015)),0,0,157⟩
/-- Rotation entry 5034 in the panel certificates modulo 241. -/
noncomputable def e241x5034 : Entry :=
  ⟨((-2745,1860,1440),(-240,1980,-3015),(-2340,-2385,-1380)),0,0,158⟩
/-- Rotation entry 5035 in the panel certificates modulo 241. -/
noncomputable def e241x5035 : Entry :=
  ⟨((-1575,-3000,-1260),(-300,-1260,3375),(3240,-1575,-300)),0,0,159⟩
/-- Rotation entry 5036 in the panel certificates modulo 241. -/
noncomputable def e241x5036 : Entry :=
  ⟨((300,-3375,-1260),(-1575,-1260,3000),(-3240,300,-1575)),0,0,160⟩
/-- Rotation entry 5037 in the panel certificates modulo 241. -/
noncomputable def e241x5037 : Entry :=
  ⟨((-1575,1260,-3000),(300,3375,1260),(-3240,-300,1575)),0,0,161⟩
/-- Rotation entry 5038 in the panel certificates modulo 241. -/
noncomputable def e241x5038 : Entry :=
  ⟨((-1860,-3015,720),(-495,-540,-3540),(-3060,1920,135)),0,0,165⟩
/-- Rotation entry 5039 in the panel certificates modulo 241. -/
noncomputable def e241x5039 : Entry :=
  ⟨((-495,-1860,3060),(-540,-3015,-1920),(-3540,720,-135)),0,0,166⟩
/-- Rotation entry 5040 in the panel certificates modulo 241. -/
noncomputable def e241x5040 : Entry :=
  ⟨((-3060,-1920,-135),(-495,540,3540),(1860,-3015,720)),0,0,168⟩
/-- Rotation entry 5041 in the panel certificates modulo 241. -/
noncomputable def e241x5041 : Entry := ⟨((495,-3540,540),(1860,720,3015),(-3060,-135,1920)),0,0,169⟩
/-- Rotation entry 5042 in the panel certificates modulo 241. -/
noncomputable def e241x5042 : Entry :=
  ⟨((495,-3060,-1860),(540,1920,-3015),(-3540,-135,-720)),0,0,170⟩
/-- Rotation entry 5043 in the panel certificates modulo 241. -/
noncomputable def e241x5043 : Entry :=
  ⟨((-720,1860,-3015),(135,-3060,-1920),(-3540,-495,540)),0,0,171⟩
/-- Rotation entry 5044 in the panel certificates modulo 241. -/
noncomputable def e241x5044 : Entry :=
  ⟨((-3060,1860,-495),(135,-720,-3540),(-1920,-3015,540)),0,0,173⟩
/-- Rotation entry 5045 in the panel certificates modulo 241. -/
noncomputable def e241x5045 : Entry :=
  ⟨((-3540,-540,-495),(-720,3015,1860),(135,1920,-3060)),0,0,175⟩
/-- Rotation entry 5046 in the panel certificates modulo 241. -/
noncomputable def e241x5046 : Entry := ⟨((-3060,-1860,495),(135,720,3540),(1920,-3015,540)),0,0,176⟩
/-- Rotation entry 5047 in the panel certificates modulo 241. -/
noncomputable def e241x5047 : Entry :=
  ⟨((-135,-3540,720),(-3060,495,1860),(-1920,-540,-3015)),0,0,177⟩
/-- Rotation entry 5048 in the panel certificates modulo 241. -/
noncomputable def e241x5048 : Entry :=
  ⟨((-3540,495,-540),(720,1860,-3015),(-135,-3060,-1920)),0,0,178⟩
/-- Rotation entry 5049 in the panel certificates modulo 241. -/
noncomputable def e241x5049 : Entry :=
  ⟨((-1380,1440,-3015),(2340,2745,240),(2385,-1860,-1980)),0,0,179⟩
/-- Rotation entry 5050 in the panel certificates modulo 241. -/
noncomputable def e241x5050 : Entry :=
  ⟨((-2385,2340,-1380),(1980,240,-3015),(-1860,-2745,-1440)),0,0,180⟩
/-- Rotation entry 5051 in the panel certificates modulo 241. -/
noncomputable def e241x5051 : Entry :=
  ⟨((1380,-3015,-1440),(2385,1980,-1860),(-2340,240,-2745)),0,0,183⟩
/-- Rotation entry 5052 in the panel certificates modulo 241. -/
noncomputable def e241x5052 : Entry :=
  ⟨((-2385,-1380,-2340),(1860,1440,-2745),(1980,-3015,-240)),0,0,184⟩
/-- Rotation entry 5053 in the panel certificates modulo 241. -/
noncomputable def e241x5053 : Entry :=
  ⟨((-3600,135,300),(135,-2400,2700),(-300,-2700,-2385)),0,0,188⟩
/-- Rotation entry 5054 in the panel certificates modulo 241. -/
noncomputable def e241x5054 : Entry :=
  ⟨((300,-2385,2700),(135,-2700,-2400),(-3600,-300,135)),0,0,189⟩
/-- Rotation entry 5055 in the panel certificates modulo 241. -/
noncomputable def e241x5055 : Entry :=
  ⟨((-2700,2385,300),(135,-300,3600),(-2400,-2700,-135)),0,0,190⟩
/-- Rotation entry 5056 in the panel certificates modulo 241. -/
noncomputable def e241x5056 : Entry :=
  ⟨((-2700,-2385,-300),(-135,-300,3600),(2400,-2700,-135)),0,0,191⟩
/-- Rotation entry 5057 in the panel certificates modulo 241. -/
noncomputable def e241x5057 : Entry := ⟨((-3600,300,-135),(135,2700,2400),(300,2385,-2700)),0,0,192⟩
/-- Rotation entry 5058 in the panel certificates modulo 241. -/
noncomputable def e241x5058 : Entry :=
  ⟨((-135,-2400,2700),(-300,2700,2385),(-3600,-135,-300)),0,0,193⟩
/-- Rotation entry 5059 in the panel certificates modulo 241. -/
noncomputable def e241x5059 : Entry :=
  ⟨((-2700,-2400,135),(2385,-2700,-300),(300,-135,3600)),0,0,195⟩
/-- Rotation entry 5060 in the panel certificates modulo 241. -/
noncomputable def e241x5060 : Entry :=
  ⟨((-2385,300,-2700),(2700,-135,-2400),(300,3600,135)),0,0,196⟩
/-- Rotation entry 5061 in the panel certificates modulo 241. -/
noncomputable def e241x5061 : Entry :=
  ⟨((-2385,-300,2700),(300,-3600,-135),(-2700,-135,-2400)),0,0,197⟩
/-- Rotation entry 5062 in the panel certificates modulo 241. -/
noncomputable def e241x5062 : Entry :=
  ⟨((-2700,2400,-135),(-300,-135,3600),(-2385,-2700,-300)),0,0,198⟩
/-- Rotation entry 5063 in the panel certificates modulo 241. -/
noncomputable def e241x5063 : Entry :=
  ⟨((-2385,-300,-2700),(2700,135,-2400),(-300,3600,-135)),0,0,199⟩
/-- Rotation entry 5064 in the panel certificates modulo 241. -/
noncomputable def e241x5064 : Entry :=
  ⟨((-2700,-2400,-135),(2385,-2700,300),(-300,135,3600)),0,0,201⟩
/-- Rotation entry 5065 in the panel certificates modulo 241. -/
noncomputable def e241x5065 : Entry :=
  ⟨((-2700,135,-2400),(300,3600,-135),(-2385,300,2700)),0,0,202⟩
/-- Rotation entry 5066 in the panel certificates modulo 241. -/
noncomputable def e241x5066 : Entry :=
  ⟨((-2400,-135,-2700),(2700,-300,-2385),(-135,-3600,300)),0,0,204⟩
/-- Rotation entry 5067 in the panel certificates modulo 241. -/
noncomputable def e241x5067 : Entry := ⟨((-3600,300,135),(300,2385,2700),(-135,-2700,2400)),0,0,206⟩
/-- Rotation entry 5068 in the panel certificates modulo 241. -/
noncomputable def e241x5068 : Entry :=
  ⟨((-2700,2385,-300),(2400,2700,-135),(-135,300,3600)),0,0,208⟩
/-- Rotation entry 5069 in the panel certificates modulo 241. -/
noncomputable def e241x5069 : Entry := ⟨((135,-3600,300),(2700,300,2385),(-2400,135,2700)),0,0,209⟩
/-- Rotation entry 5070 in the panel certificates modulo 241. -/
noncomputable def e241x5070 : Entry :=
  ⟨((-3600,135,-300),(-135,2400,2700),(-300,-2700,2385)),0,0,210⟩
/-- Rotation entry 5071 in the panel certificates modulo 241. -/
noncomputable def e241x5071 : Entry :=
  ⟨((-3060,720,1785),(1260,-1785,2880),(-1455,-3060,-1260)),0,0,211⟩
/-- Rotation entry 5072 in the panel certificates modulo 241. -/
noncomputable def e241x5072 : Entry :=
  ⟨((-1455,-1260,3060),(-1260,-2880,-1785),(-3060,1785,-720)),0,0,212⟩
/-- Rotation entry 5073 in the panel certificates modulo 241. -/
noncomputable def e241x5073 : Entry :=
  ⟨((-1455,3060,1260),(1260,1785,-2880),(-3060,-720,-1785)),0,0,214⟩
/-- Rotation entry 5074 in the panel certificates modulo 241. -/
noncomputable def e241x5074 : Entry :=
  ⟨((-1785,1260,-2880),(3060,1455,-1260),(-720,3060,1785)),0,0,216⟩
/-- Rotation entry 5075 in the panel certificates modulo 241. -/
noncomputable def e241x5075 : Entry :=
  ⟨((-3060,-1260,-1455),(1785,-2880,-1260),(-720,-1785,3060)),0,0,217⟩
/-- Rotation entry 5076 in the panel certificates modulo 241. -/
noncomputable def e241x5076 : Entry :=
  ⟨((-1260,-3060,1455),(1785,720,3060),(2880,-1785,-1260)),0,0,218⟩
/-- Rotation entry 5077 in the panel certificates modulo 241. -/
noncomputable def e241x5077 : Entry :=
  ⟨((-2880,-1785,-1260),(1785,-720,-3060),(1260,-3060,1455)),0,0,219⟩
/-- Rotation entry 5078 in the panel certificates modulo 241. -/
noncomputable def e241x5078 : Entry :=
  ⟨((-3060,1260,1455),(1785,2880,1260),(720,-1785,3060)),0,0,220⟩
/-- Rotation entry 5079 in the panel certificates modulo 241. -/
noncomputable def e241x5079 : Entry :=
  ⟨((-3060,1455,-1260),(-1785,-1260,2880),(-720,-3060,-1785)),0,0,221⟩
/-- Rotation entry 5080 in the panel certificates modulo 241. -/
noncomputable def e241x5080 : Entry :=
  ⟨((-1785,-1260,-2880),(720,3060,-1785),(-3060,1455,1260)),0,0,223⟩
/-- Rotation entry 5081 in the panel certificates modulo 241. -/
noncomputable def e241x5081 : Entry :=
  ⟨((-2880,1260,1785),(1260,-1455,3060),(-1785,-3060,-720)),0,0,224⟩
/-- Rotation entry 5082 in the panel certificates modulo 241. -/
noncomputable def e241x5082 : Entry :=
  ⟨((-1785,720,-3060),(2880,1785,-1260),(-1260,3060,1455)),0,0,225⟩
/-- Rotation entry 5083 in the panel certificates modulo 241. -/
noncomputable def e241x5083 : Entry :=
  ⟨((-1785,-2880,1260),(-720,1785,3060),(-3060,1260,-1455)),0,0,226⟩
/-- Rotation entry 5084 in the panel certificates modulo 241. -/
noncomputable def e241x5084 : Entry :=
  ⟨((-720,-1785,-3060),(1785,-2880,1260),(-3060,-1260,1455)),0,0,227⟩
/-- Rotation entry 5085 in the panel certificates modulo 241. -/
noncomputable def e241x5085 : Entry :=
  ⟨((-1785,-720,3060),(-2880,1785,-1260),(-1260,-3060,-1455)),0,0,228⟩
/-- Rotation entry 5086 in the panel certificates modulo 241. -/
noncomputable def e241x5086 : Entry :=
  ⟨((-2880,-1260,-1785),(1785,-3060,-720),(-1260,-1455,3060)),0,0,229⟩
/-- Rotation entry 5087 in the panel certificates modulo 241. -/
noncomputable def e241x5087 : Entry :=
  ⟨((720,-3060,1785),(1785,-1260,-2880),(-3060,-1455,-1260)),0,0,230⟩
/-- Rotation entry 5088 in the panel certificates modulo 241. -/
noncomputable def e241x5088 : Entry :=
  ⟨((-3060,-720,1785),(1455,-3060,1260),(-1260,-1785,-2880)),0,0,232⟩
/-- Rotation entry 5089 in the panel certificates modulo 241. -/
noncomputable def e241x5089 : Entry :=
  ⟨((-3060,720,-1785),(1455,3060,-1260),(1260,-1785,-2880)),0,0,233⟩
/-- Rotation entry 5090 in the panel certificates modulo 241. -/
noncomputable def e241x5090 : Entry :=
  ⟨((-1260,-2880,1785),(-3060,1785,720),(-1455,-1260,-3060)),0,0,234⟩
/-- Rotation entry 5091 in the panel certificates modulo 241. -/
noncomputable def e241x5091 : Entry := ⟨((-240,225,-3600),(3600,240,-225),(225,-3600,-240)),0,0,235⟩
/-- Rotation entry 5092 in the panel certificates modulo 241. -/
noncomputable def e241x5092 : Entry := ⟨((-3600,225,240),(240,3600,225),(225,-240,3600)),0,0,236⟩
/-- Rotation entry 5093 in the panel certificates modulo 241. -/
noncomputable def e241x5093 : Entry := ⟨((-3600,-225,-240),(-240,3600,225),(225,240,-3600)),0,0,237⟩
/-- Rotation entry 5094 in the panel certificates modulo 241. -/
noncomputable def e241x5094 : Entry := ⟨((240,225,-3600),(3600,-240,225),(-225,-3600,-240)),0,0,238⟩
/-- Rotation entry 5095 in the panel certificates modulo 241. -/
noncomputable def e241x5095 : Entry :=
  ⟨((-3600,-240,-225),(-225,3600,-240),(240,-225,-3600)),0,0,241⟩
/-- Rotation entry 5096 in the panel certificates modulo 241. -/
noncomputable def e241x5096 : Entry := ⟨((-3600,225,-240),(225,-240,-3600),(240,3600,-225)),0,0,242⟩
/-- Rotation entry 5097 in the panel certificates modulo 241. -/
noncomputable def e241x5097 : Entry :=
  ⟨((-1765,2290,-2170),(-1510,1570,2885),(-2770,-2315,-190)),3,0,8⟩
/-- Rotation entry 5098 in the panel certificates modulo 241. -/
noncomputable def e241x5098 : Entry :=
  ⟨((-1370,1685,2890),(485,3190,-1630),(-3310,-230,-1435)),3,0,13⟩
/-- Rotation entry 5099 in the panel certificates modulo 241. -/
noncomputable def e241x5099 : Entry := ⟨((-3310,1435,230),(485,1630,-3190),(1370,2890,1685)),3,0,16⟩
/-- Rotation entry 5100 in the panel certificates modulo 241. -/
noncomputable def e241x5100 : Entry :=
  ⟨((-3355,-1010,890),(-1210,3310,-805),(590,1045,3410)),3,0,17⟩
/-- Rotation entry 5101 in the panel certificates modulo 241. -/
noncomputable def e241x5101 : Entry :=
  ⟨((-1750,1750,-2635),(-3125,-490,1750),(-490,-3125,-1750)),3,0,44⟩
/-- Rotation entry 5102 in the panel certificates modulo 241. -/
noncomputable def e241x5102 : Entry :=
  ⟨((-2725,-2150,1010),(1850,-2885,-1150),(1490,-350,3275)),3,0,50⟩
/-- Rotation entry 5103 in the panel certificates modulo 241. -/
noncomputable def e241x5103 : Entry :=
  ⟨((-3410,590,1045),(805,-1210,3310),(-890,-3355,-1010)),3,0,56⟩
/-- Rotation entry 5104 in the panel certificates modulo 241. -/
noncomputable def e241x5104 : Entry :=
  ⟨((-2410,-2690,155),(-2410,2245,1490),(1205,-890,3290)),3,0,66⟩
/-- Rotation entry 5105 in the panel certificates modulo 241. -/
noncomputable def e241x5105 : Entry :=
  ⟨((-1010,-3310,1045),(-890,-805,-3410),(-3355,1210,590)),3,0,67⟩
/-- Rotation entry 5106 in the panel certificates modulo 241. -/
noncomputable def e241x5106 : Entry := ⟨((-3490,-350,875),(875,-2450,2510),(350,2635,2450)),3,0,74⟩
/-- Rotation entry 5107 in the panel certificates modulo 241. -/
noncomputable def e241x5107 : Entry :=
  ⟨((-3410,110,1195),(-155,-3610,-110),(-1190,155,-3410)),3,0,112⟩
/-- Rotation entry 5108 in the panel certificates modulo 241. -/
noncomputable def e241x5108 : Entry :=
  ⟨((-3010,715,-1870),(715,-2770,-2210),(1870,2210,-2165)),3,0,124⟩
/-- Rotation entry 5109 in the panel certificates modulo 241. -/
noncomputable def e241x5109 : Entry :=
  ⟨((-1510,-2315,2330),(2470,890,2485),(-2165,2630,1210)),3,0,134⟩
/-- Rotation entry 5110 in the panel certificates modulo 241. -/
noncomputable def e241x5110 : Entry :=
  ⟨((-2645,2210,1090),(2290,2795,-110),(-910,610,-3445)),3,0,137⟩
/-- Rotation entry 5111 in the panel certificates modulo 241. -/
noncomputable def e241x5111 : Entry :=
  ⟨((-2170,-2510,-1435),(-1285,-770,3290),(-2590,2485,-430)),3,0,153⟩
/-- Rotation entry 5112 in the panel certificates modulo 241. -/
noncomputable def e241x5112 : Entry :=
  ⟨((-2590,-1835,1730),(965,1570,3110),(2330,-2690,635)),3,0,164⟩
/-- Rotation entry 5113 in the panel certificates modulo 241. -/
noncomputable def e241x5113 : Entry :=
  ⟨((-2210,-715,2770),(1870,-3010,715),(-2165,-1870,-2210)),3,0,167⟩
/-- Rotation entry 5114 in the panel certificates modulo 241. -/
noncomputable def e241x5114 : Entry :=
  ⟨((-2590,-2510,245),(2390,-2555,-910),(-805,490,-3490)),3,0,172⟩
/-- Rotation entry 5115 in the panel certificates modulo 241. -/
noncomputable def e241x5115 : Entry :=
  ⟨((-1765,2770,-1510),(2290,2315,1570),(-2170,190,2885)),3,0,185⟩
/-- Rotation entry 5116 in the panel certificates modulo 241. -/
noncomputable def e241x5116 : Entry :=
  ⟨((-790,2590,-2395),(-1090,2155,2690),(-3355,-1310,-310)),3,0,187⟩
/-- Rotation entry 5117 in the panel certificates modulo 241. -/
noncomputable def e241x5117 : Entry :=
  ⟨((-2690,-2245,-890),(-155,1490,-3290),(2410,-2410,-1205)),3,0,194⟩
/-- Rotation entry 5118 in the panel certificates modulo 241. -/
noncomputable def e241x5118 : Entry :=
  ⟨((-2245,-2690,890),(1490,-155,3290),(-2410,2410,1205)),3,0,203⟩
/-- Rotation entry 5119 in the panel certificates modulo 241. -/
noncomputable def e241x5119 : Entry :=
  ⟨((-790,2395,-2590),(3355,-310,-1310),(-1090,-2690,-2155)),3,0,205⟩
/-- Rotation entry 5120 in the panel certificates modulo 241. -/
noncomputable def e241x5120 : Entry :=
  ⟨((-2155,-2690,-1090),(1310,310,-3355),(-2590,2395,-790)),3,0,207⟩
/-- Rotation entry 5121 in the panel certificates modulo 241. -/
noncomputable def e241x5121 : Entry :=
  ⟨((-2395,310,2690),(2590,1310,2155),(790,-3355,1090)),3,0,213⟩
/-- Rotation entry 5122 in the panel certificates modulo 241. -/
noncomputable def e241x5122 : Entry :=
  ⟨((-1675,1150,2990),(1150,3365,-650),(-2990,650,-1925)),3,0,215⟩
/-- Rotation entry 5123 in the panel certificates modulo 241. -/
noncomputable def e241x5123 : Entry := ⟨((-485,890,-3470),(3530,715,-310),(610,-3430,-965)),3,0,222⟩
/-- Rotation entry 5124 in the panel certificates modulo 241. -/
noncomputable def e241x5124 : Entry :=
  ⟨((-2165,-2470,1510),(1210,-2485,-2330),(2630,-890,2315)),3,0,239⟩
/-- Rotation entry 5125 in the panel certificates modulo 241. -/
noncomputable def e241x5125 : Entry :=
  ⟨((-1428,-729,-3240),(729,3372,-1080),(3240,-1080,-1185)),0,1,21⟩
/-- Rotation entry 5126 in the panel certificates modulo 241. -/
noncomputable def e241x5126 : Entry :=
  ⟨((-3393,-1224,240),(-1080,2535,-2340),(-624,2268,2745)),0,1,37⟩
/-- Rotation entry 5127 in the panel certificates modulo 241. -/
noncomputable def e241x5127 : Entry :=
  ⟨((-3033,-1944,-300),(-1644,2808,-1575),(-1080,1185,3240)),0,1,52⟩
/-- Rotation entry 5128 in the panel certificates modulo 241. -/
noncomputable def e241x5128 : Entry :=
  ⟨((-2385,-1980,-1860),(2508,-2556,-495),(1044,1617,-3060)),0,1,69⟩
/-- Rotation entry 5129 in the panel certificates modulo 241. -/
noncomputable def e241x5129 : Entry :=
  ⟨((-504,-2772,-2265),(3000,-1575,1260),(1953,1704,-2520)),0,1,75⟩
/-- Rotation entry 5130 in the panel certificates modulo 241. -/
noncomputable def e241x5130 : Entry :=
  ⟨((-1575,-300,3240),(3156,-1017,1440),(-792,-3456,-705)),0,1,78⟩
/-- Rotation entry 5131 in the panel certificates modulo 241. -/
noncomputable def e241x5131 : Entry :=
  ⟨((324,1332,-3345),(-657,3324,1260),(-3540,-495,-540)),0,1,89⟩
/-- Rotation entry 5132 in the panel certificates modulo 241. -/
noncomputable def e241x5132 : Entry :=
  ⟨((-3129,1728,-540),(1728,2529,-1920),(540,1920,3015)),0,1,92⟩
/-- Rotation entry 5133 in the panel certificates modulo 241. -/
noncomputable def e241x5133 : Entry :=
  ⟨((-3000,-1575,-1260),(-2016,2412,1785),(-63,-2184,2880)),0,1,99⟩
/-- Rotation entry 5134 in the panel certificates modulo 241. -/
noncomputable def e241x5134 : Entry :=
  ⟨((-3519,-792,240),(-792,2919,-1980),(-240,1980,3015)),0,1,104⟩
/-- Rotation entry 5135 in the panel certificates modulo 241. -/
noncomputable def e241x5135 : Entry :=
  ⟨((1224,-2268,-2535),(240,2745,-2340),(-3393,-624,-1080)),0,1,117⟩
/-- Rotation entry 5136 in the panel certificates modulo 241. -/
noncomputable def e241x5136 : Entry :=
  ⟨((-300,-1575,-3240),(3033,1644,-1080),(1944,-2808,1185)),0,1,127⟩
/-- Rotation entry 5137 in the panel certificates modulo 241. -/
noncomputable def e241x5137 : Entry :=
  ⟨((-2508,-1044,2385),(-2556,1617,-1980),(-495,-3060,-1860)),0,1,163⟩
/-- Rotation entry 5138 in the panel certificates modulo 241. -/
noncomputable def e241x5138 : Entry := ⟨((-57,324,-3600),(1980,3015,240),(-3024,1968,225)),0,1,181⟩
/-- Rotation entry 5139 in the panel certificates modulo 241. -/
noncomputable def e241x5139 : Entry :=
  ⟨((-3312,159,-1440),(-441,3312,1380),(-1380,-1440,3015)),0,1,186⟩
/-- Rotation entry 5140 in the panel certificates modulo 241. -/
noncomputable def e241x5140 : Entry :=
  ⟨((-2520,-351,-2568),(-2535,1080,2340),(540,3432,-999)),0,5,37⟩
/-- Rotation entry 5141 in the panel certificates modulo 241. -/
noncomputable def e241x5141 : Entry :=
  ⟨((-1080,-3393,-624),(-2340,240,2745),(2535,-1224,2268)),0,5,69⟩
/-- Rotation entry 5142 in the panel certificates modulo 241. -/
noncomputable def e241x5142 : Entry :=
  ⟨((1455,-3204,828),(-1260,300,3375),(-3060,-1647,-996)),0,5,75⟩
/-- Rotation entry 5143 in the panel certificates modulo 241. -/
noncomputable def e241x5143 : Entry :=
  ⟨((-1455,-828,-3204),(-1260,3375,-300),(3060,996,-1647)),0,5,78⟩
/-- Rotation entry 5144 in the panel certificates modulo 241. -/
noncomputable def e241x5144 : Entry :=
  ⟨((-2400,-1512,-2241),(135,-3060,1920),(2700,-1191,-2088)),0,5,89⟩
/-- Rotation entry 5145 in the panel certificates modulo 241. -/
noncomputable def e241x5145 : Entry :=
  ⟨((-135,-3372,-1296),(720,-1296,3297),(3540,135,-720)),0,5,92⟩
/-- Rotation entry 5146 in the panel certificates modulo 241. -/
noncomputable def e241x5146 : Entry := ⟨((-3345,684,-1188),(540,3537,516),(1260,300,-3375)),0,5,99⟩
/-- Rotation entry 5147 in the panel certificates modulo 241. -/
noncomputable def e241x5147 : Entry :=
  ⟨((240,-1980,-3015),(225,3024,-1968),(-3600,57,-324)),0,5,104⟩
/-- Rotation entry 5148 in the panel certificates modulo 241. -/
noncomputable def e241x5148 : Entry :=
  ⟨((-2265,-504,-2772),(-2520,1953,1704),(1260,3000,-1575)),0,5,127⟩
/-- Rotation entry 5149 in the panel certificates modulo 241. -/
noncomputable def e241x5149 : Entry :=
  ⟨((300,-2961,2052),(-2385,1380,2340),(-2700,-1548,-1839)),0,5,181⟩
/-- Rotation entry 5150 in the panel certificates modulo 241. -/
noncomputable def e241x5150 : Entry :=
  ⟨((-2385,-1860,-1980),(300,-2799,2268),(2700,-1332,-2001)),0,5,186⟩
/-- Rotation entry 5151 in the panel certificates modulo 241. -/
noncomputable def e241x5151 : Entry :=
  ⟨((-1260,2880,-1785),(3000,63,-2016),(-1575,-2184,-2412)),0,5,231⟩
/-- Rotation entry 5152 in the panel certificates modulo 241. -/
noncomputable def e241x5152 : Entry :=
  ⟨((-610,2533,-2506),(965,-2330,-2590),(-3430,-1106,-283)),3,5,21⟩
/-- Rotation entry 5153 in the panel certificates modulo 241. -/
noncomputable def e241x5153 : Entry :=
  ⟨((1070,118,-3451),(1490,-3275,350),(-3115,-1526,-1018)),3,5,52⟩
/-- Rotation entry 5154 in the panel certificates modulo 241. -/
noncomputable def e241x5154 : Entry :=
  ⟨((-2630,677,2386),(2165,-1070,2690),(-1210,-3386,-373)),3,5,117⟩
/-- Rotation entry 5155 in the panel certificates modulo 241. -/
noncomputable def e241x5155 : Entry := ⟨((-2169,0,2892),(2892,0,2169),(0,3615,0)),0,3,0⟩
/-- Rotation entry 5156 in the panel certificates modulo 241. -/
noncomputable def e241x5156 : Entry := ⟨((-482,-2651,2410),(3374,482,1205),(-1205,2410,2410)),1,1,0⟩
/-- Rotation entry 5157 in the panel certificates modulo 241. -/
noncomputable def e241x5157 : Entry := ⟨((482,-3374,1205),(2410,1205,2410),(-2651,482,2410)),3,1,0⟩
/-- Rotation entry 5158 in the panel certificates modulo 241. -/
noncomputable def e241x5158 : Entry :=
  ⟨((-1205,-3374,-482),(2410,-1205,2410),(2410,-482,-2651)),1,5,0⟩
/-- Rotation entry 5159 in the panel certificates modulo 241. -/
noncomputable def e241x5159 : Entry :=
  ⟨((-2535,1080,2340),(2340,2340,1455),(1080,-2535,2340)),0,0,37⟩
/-- Rotation entry 5160 in the panel certificates modulo 241. -/
noncomputable def e241x5160 : Entry :=
  ⟨((-2535,-1080,-2340),(-2340,2340,1455),(-1080,-2535,2340)),0,0,44⟩
/-- Rotation entry 5161 in the panel certificates modulo 241. -/
noncomputable def e241x5161 : Entry :=
  ⟨((-2385,-1860,1980),(-2340,2745,-240),(1380,1440,3015)),0,0,68⟩
/-- Rotation entry 5162 in the panel certificates modulo 241. -/
noncomputable def e241x5162 : Entry :=
  ⟨((-2385,-1380,2340),(-1980,3015,-240),(1860,1440,2745)),0,0,70⟩
/-- Rotation entry 5163 in the panel certificates modulo 241. -/
noncomputable def e241x5163 : Entry :=
  ⟨((-3240,1575,-300),(-300,-1260,-3375),(1575,3000,-1260)),0,0,76⟩
/-- Rotation entry 5164 in the panel certificates modulo 241. -/
noncomputable def e241x5164 : Entry := ⟨((-3540,495,540),(-135,-3060,1920),(720,1860,3015)),0,0,84⟩
/-- Rotation entry 5165 in the panel certificates modulo 241. -/
noncomputable def e241x5165 : Entry :=
  ⟨((-1860,-3015,-720),(3060,-1920,135),(495,540,-3540)),0,0,95⟩
/-- Rotation entry 5166 in the panel certificates modulo 241. -/
noncomputable def e241x5166 : Entry :=
  ⟨((-3015,-1920,-540),(720,-135,-3540),(-1860,3060,-495)),0,0,124⟩
/-- Rotation entry 5167 in the panel certificates modulo 241. -/
noncomputable def e241x5167 : Entry :=
  ⟨((-3015,-1980,240),(1440,-1860,2745),(-1380,2385,2340)),0,0,126⟩
/-- Rotation entry 5168 in the panel certificates modulo 241. -/
noncomputable def e241x5168 : Entry :=
  ⟨((1260,-3000,1575),(-300,1575,3240),(-3375,-1260,300)),0,0,134⟩
/-- Rotation entry 5169 in the panel certificates modulo 241. -/
noncomputable def e241x5169 : Entry := ⟨((-1920,135,3060),(3015,720,1860),(540,-3540,495)),0,0,137⟩
/-- Rotation entry 5170 in the panel certificates modulo 241. -/
noncomputable def e241x5170 : Entry :=
  ⟨((-240,-2745,-2340),(-3015,1440,-1380),(-1980,-1860,2385)),0,0,143⟩
/-- Rotation entry 5171 in the panel certificates modulo 241. -/
noncomputable def e241x5171 : Entry :=
  ⟨((-3015,1860,-720),(540,-495,-3540),(1920,3060,-135)),0,0,145⟩
/-- Rotation entry 5172 in the panel certificates modulo 241. -/
noncomputable def e241x5172 : Entry :=
  ⟨((-495,-540,-3540),(-1860,-3015,720),(-3060,1920,135)),0,0,165⟩
/-- Rotation entry 5173 in the panel certificates modulo 241. -/
noncomputable def e241x5173 : Entry :=
  ⟨((-720,-3015,-1860),(-135,1920,-3060),(3540,-540,-495)),0,0,174⟩
/-- Rotation entry 5174 in the panel certificates modulo 241. -/
noncomputable def e241x5174 : Entry :=
  ⟨((-135,-300,3600),(-2400,2700,135),(-2700,-2385,-300)),0,0,191⟩
/-- Rotation entry 5175 in the panel certificates modulo 241. -/
noncomputable def e241x5175 : Entry :=
  ⟨((-1455,-1260,-3060),(-3060,1785,720),(-1260,-2880,1785)),0,0,234⟩
/-- Rotation entry 5176 in the panel certificates modulo 241. -/
noncomputable def e241x5176 : Entry :=
  ⟨((-240,-225,3600),(-225,-3600,-240),(-3600,240,-225)),0,0,238⟩
/-- Rotation entry 5177 in the panel certificates modulo 241. -/
noncomputable def e241x5177 : Entry := ⟨((-85,-2170,-2890),(170,-2890,2165),(-3610,-85,170)),1,0,8⟩
/-- Rotation entry 5178 in the panel certificates modulo 241. -/
noncomputable def e241x5178 : Entry := ⟨((-190,5,-3610),(-190,-3610,5),(-3605,190,190)),1,0,13⟩
/-- Rotation entry 5179 in the panel certificates modulo 241. -/
noncomputable def e241x5179 : Entry :=
  ⟨((-3310,230,-1435),(1370,1685,-2890),(485,-3190,-1630)),1,0,15⟩
/-- Rotation entry 5180 in the panel certificates modulo 241. -/
noncomputable def e241x5180 : Entry :=
  ⟨((-1750,3125,-490),(-1750,-490,3125),(-2635,-1750,-1750)),1,0,16⟩
/-- Rotation entry 5181 in the panel certificates modulo 241. -/
noncomputable def e241x5181 : Entry :=
  ⟨((-350,-1490,-3275),(-2150,2725,-1010),(-2885,-1850,1150)),1,0,21⟩
/-- Rotation entry 5182 in the panel certificates modulo 241. -/
noncomputable def e241x5182 : Entry :=
  ⟨((-2510,2485,-770),(2170,2590,1285),(-1435,-430,3290)),1,0,24⟩
/-- Rotation entry 5183 in the panel certificates modulo 241. -/
noncomputable def e241x5183 : Entry :=
  ⟨((-1285,-2590,-2170),(770,-2485,2510),(3290,-430,-1435)),1,0,52⟩
/-- Rotation entry 5184 in the panel certificates modulo 241. -/
noncomputable def e241x5184 : Entry :=
  ⟨((-2170,-190,2885),(-2290,2315,-1570),(-1765,-2770,-1510)),1,0,74⟩
/-- Rotation entry 5185 in the panel certificates modulo 241. -/
noncomputable def e241x5185 : Entry :=
  ⟨((-2630,-2165,1210),(-890,2470,2485),(-2315,1510,-2330)),1,0,78⟩
/-- Rotation entry 5186 in the panel certificates modulo 241. -/
noncomputable def e241x5186 : Entry := ⟨((-2390,-2555,910),(2590,-2510,-245),(805,490,3490)),1,0,83⟩
/-- Rotation entry 5187 in the panel certificates modulo 241. -/
noncomputable def e241x5187 : Entry :=
  ⟨((790,-3470,-635),(2885,1010,-1930),(-2030,85,-2990)),1,0,88⟩
/-- Rotation entry 5188 in the panel certificates modulo 241. -/
noncomputable def e241x5188 : Entry :=
  ⟨((-2210,1090,-2645),(-2795,-110,2290),(-610,-3445,-910)),1,0,89⟩
/-- Rotation entry 5189 in the panel certificates modulo 241. -/
noncomputable def e241x5189 : Entry :=
  ⟨((-2885,-350,-2150),(1150,-3275,-1010),(-1850,-1490,2725)),1,0,92⟩
/-- Rotation entry 5190 in the panel certificates modulo 241. -/
noncomputable def e241x5190 : Entry :=
  ⟨((-2315,-2330,1510),(-890,2485,2470),(-2630,1210,-2165)),1,0,99⟩
/-- Rotation entry 5191 in the panel certificates modulo 241. -/
noncomputable def e241x5191 : Entry :=
  ⟨((-2165,-2690,-1070),(2830,-1685,-1490),(610,-1730,3115)),1,0,112⟩
/-- Rotation entry 5192 in the panel certificates modulo 241. -/
noncomputable def e241x5192 : Entry :=
  ⟨((85,-3470,-1010),(-2990,-635,1930),(-2030,790,-2885)),1,0,127⟩
/-- Rotation entry 5193 in the panel certificates modulo 241. -/
noncomputable def e241x5193 : Entry :=
  ⟨((-3115,-610,1730),(1070,2165,2690),(1490,-2830,1685)),1,0,153⟩
/-- Rotation entry 5194 in the panel certificates modulo 241. -/
noncomputable def e241x5194 : Entry :=
  ⟨((-2165,-2210,1870),(-2210,2770,715),(1870,715,3010)),1,0,163⟩
/-- Rotation entry 5195 in the panel certificates modulo 241. -/
noncomputable def e241x5195 : Entry :=
  ⟨((-2990,-2030,85),(-635,790,-3470),(1930,-2885,-1010)),1,0,164⟩
/-- Rotation entry 5196 in the panel certificates modulo 241. -/
noncomputable def e241x5196 : Entry :=
  ⟨((-430,-2590,-2485),(-1435,-2170,2510),(-3290,1285,-770)),1,0,179⟩
/-- Rotation entry 5197 in the panel certificates modulo 241. -/
noncomputable def e241x5197 : Entry :=
  ⟨((-490,-3550,-475),(-1450,635,-3250),(-3275,250,1510)),1,0,186⟩
/-- Rotation entry 5198 in the panel certificates modulo 241. -/
noncomputable def e241x5198 : Entry :=
  ⟨((245,-910,-3490),(-2590,2390,-805),(-2510,-2555,490)),1,0,187⟩
/-- Rotation entry 5199 in the panel certificates modulo 241. -/
noncomputable def e241x5199 : Entry :=
  ⟨((-3445,-1090,110),(-910,2645,-2290),(-610,2210,2795)),1,0,194⟩

end Sun273568.Panels

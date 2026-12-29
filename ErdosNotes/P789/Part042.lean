import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v28664 : checked 14 28664 = true := by decide +kernel
theorem v57330 : checked 15 57330 = true := by decide +kernel
theorem v114662 : checked 16 114662 = true := by decide +kernel
theorem v229326 : checked 17 229326 = true := by decide +kernel
theorem v458654 : checked 18 458654 = true := by decide +kernel
theorem v917310 : checked 19 917310 = true := by decide +kernel
theorem v1834622 : checked 20 1834622 = true := by decide +kernel
theorem v3669246 : checked 21 3669246 = true := by decide +kernel
theorem v7338494 : checked 22 7338494 = true := by decide +kernel
theorem v7338495 : checked 22 7338495 = true := by decide +kernel
theorem v3669247 : checked 21 3669247 = true := join 21 3669247 (by decide +kernel) v7338494 v7338495
theorem v1834623 : checked 20 1834623 = true := join 20 1834623 (by decide +kernel) v3669246 v3669247
theorem v917311 : checked 19 917311 = true := join 19 917311 (by decide +kernel) v1834622 v1834623
theorem v458655 : checked 18 458655 = true := join 18 458655 (by decide +kernel) v917310 v917311
theorem v229327 : checked 17 229327 = true := join 17 229327 (by decide +kernel) v458654 v458655
theorem v114663 : checked 16 114663 = true := join 16 114663 (by decide +kernel) v229326 v229327
theorem v57331 : checked 15 57331 = true := join 15 57331 (by decide +kernel) v114662 v114663
theorem v28665 : checked 14 28665 = true := join 14 28665 (by decide +kernel) v57330 v57331
theorem v14332 : checked 13 14332 = true := join 13 14332 (by decide +kernel) v28664 v28665
theorem v57332 : checked 15 57332 = true := by decide +kernel
theorem v114666 : checked 16 114666 = true := by decide +kernel
theorem v114667 : checked 16 114667 = true := by decide +kernel
theorem v57333 : checked 15 57333 = true := join 15 57333 (by decide +kernel) v114666 v114667
theorem v28666 : checked 14 28666 = true := join 14 28666 (by decide +kernel) v57332 v57333
theorem v114668 : checked 16 114668 = true := by decide +kernel
theorem v229338 : checked 17 229338 = true := by decide +kernel
theorem v458678 : checked 18 458678 = true := by decide +kernel
theorem v917358 : checked 19 917358 = true := by decide +kernel
theorem v1834718 : checked 20 1834718 = true := by decide +kernel
theorem v1834719 : checked 20 1834719 = true := by decide +kernel
theorem v917359 : checked 19 917359 = true := join 19 917359 (by decide +kernel) v1834718 v1834719
theorem v458679 : checked 18 458679 = true := join 18 458679 (by decide +kernel) v917358 v917359
theorem v229339 : checked 17 229339 = true := join 17 229339 (by decide +kernel) v458678 v458679
theorem v114669 : checked 16 114669 = true := join 16 114669 (by decide +kernel) v229338 v229339
theorem v57334 : checked 15 57334 = true := join 15 57334 (by decide +kernel) v114668 v114669
theorem v229340 : checked 17 229340 = true := by decide +kernel
theorem v458682 : checked 18 458682 = true := by decide +kernel
theorem v917366 : checked 19 917366 = true := by decide +kernel
theorem v1834734 : checked 20 1834734 = true := by decide +kernel
theorem v1834735 : checked 20 1834735 = true := by decide +kernel
theorem v917367 : checked 19 917367 = true := join 19 917367 (by decide +kernel) v1834734 v1834735
theorem v458683 : checked 18 458683 = true := join 18 458683 (by decide +kernel) v917366 v917367
theorem v229341 : checked 17 229341 = true := join 17 229341 (by decide +kernel) v458682 v458683
theorem v114670 : checked 16 114670 = true := join 16 114670 (by decide +kernel) v229340 v229341
theorem v229342 : checked 17 229342 = true := by decide +kernel
theorem v917372 : checked 19 917372 = true := by decide +kernel
theorem v1834746 : checked 20 1834746 = true := by decide +kernel
theorem v3669494 : checked 21 3669494 = true := by decide +kernel
theorem v3669495 : checked 21 3669495 = true := by decide +kernel
theorem v1834747 : checked 20 1834747 = true := join 20 1834747 (by decide +kernel) v3669494 v3669495
theorem v917373 : checked 19 917373 = true := join 19 917373 (by decide +kernel) v1834746 v1834747
theorem v458686 : checked 18 458686 = true := join 18 458686 (by decide +kernel) v917372 v917373
theorem v1834748 : checked 20 1834748 = true := by decide +kernel
theorem v1834749 : checked 20 1834749 = true := by decide +kernel
theorem v917374 : checked 19 917374 = true := join 19 917374 (by decide +kernel) v1834748 v1834749
theorem v1834750 : checked 20 1834750 = true := by decide +kernel
theorem v3669502 : checked 21 3669502 = true := by decide +kernel
theorem v14678012 : checked 23 14678012 = true := by decide +kernel
theorem v14678013 : checked 23 14678013 = true := by decide +kernel
theorem v7339006 : checked 22 7339006 = true := join 22 7339006 (by decide +kernel) v14678012 v14678013
theorem v29356028 : checked 24 29356028 = true := by decide +kernel
theorem v58712058 : checked 25 58712058 = true := by decide +kernel
theorem v58712059 : checked 25 58712059 = true := by decide +kernel
theorem v29356029 : checked 24 29356029 = true := join 24 29356029 (by decide +kernel) v58712058 v58712059
theorem v14678014 : checked 23 14678014 = true := join 23 14678014 (by decide +kernel) v29356028 v29356029
theorem v29356030 : checked 24 29356030 = true := by decide +kernel
theorem v58712062 : checked 25 58712062 = true := by decide +kernel
theorem v117424126 : checked 26 117424126 = true := by decide +kernel
theorem v234848254 : checked 27 234848254 = true := by decide +kernel
theorem v469696510 : checked 28 469696510 = true := by decide +kernel
theorem v939393022 : checked 29 939393022 = true := by decide +kernel
theorem v1878786046 : checked 30 1878786046 = true := by decide +kernel
theorem v3757572094 : checked 31 3757572094 = true := by decide +kernel
theorem v7515144190 : checked 32 7515144190 = true := by decide +kernel
theorem v15030288382 : checked 33 15030288382 = true := by decide +kernel
theorem v30060576766 : checked 34 30060576766 = true := by decide +kernel
theorem v60121153534 : checked 35 60121153534 = true := by decide +kernel
theorem v120242307070 : checked 36 120242307070 = true := by decide +kernel
theorem v240484614142 : checked 37 240484614142 = true := by decide +kernel
theorem v480969228286 : checked 38 480969228286 = true := by decide +kernel
theorem v961938456574 : checked 39 961938456574 = true := by decide +kernel
theorem v1923876913150 : checked 40 1923876913150 = true := by decide +kernel
theorem v3847753826302 : checked 41 3847753826302 = true := by decide +kernel
theorem v7695507652606 : checked 42 7695507652606 = true := by decide +kernel
theorem v15391015305214 : checked 43 15391015305214 = true := by decide +kernel
theorem v15391015305215 : checked 43 15391015305215 = true := by decide +kernel
theorem v7695507652607 : checked 42 7695507652607 = true := join 42 7695507652607 (by decide +kernel) v15391015305214 v15391015305215
theorem v3847753826303 : checked 41 3847753826303 = true := join 41 3847753826303 (by decide +kernel) v7695507652606 v7695507652607
theorem v1923876913151 : checked 40 1923876913151 = true := join 40 1923876913151 (by decide +kernel) v3847753826302 v3847753826303
theorem v961938456575 : checked 39 961938456575 = true := join 39 961938456575 (by decide +kernel) v1923876913150 v1923876913151
theorem v480969228287 : checked 38 480969228287 = true := join 38 480969228287 (by decide +kernel) v961938456574 v961938456575
theorem v240484614143 : checked 37 240484614143 = true := join 37 240484614143 (by decide +kernel) v480969228286 v480969228287
theorem v120242307071 : checked 36 120242307071 = true := join 36 120242307071 (by decide +kernel) v240484614142 v240484614143
theorem v60121153535 : checked 35 60121153535 = true := join 35 60121153535 (by decide +kernel) v120242307070 v120242307071
theorem v30060576767 : checked 34 30060576767 = true := join 34 30060576767 (by decide +kernel) v60121153534 v60121153535
theorem v15030288383 : checked 33 15030288383 = true := join 33 15030288383 (by decide +kernel) v30060576766 v30060576767
theorem v7515144191 : checked 32 7515144191 = true := join 32 7515144191 (by decide +kernel) v15030288382 v15030288383
theorem v3757572095 : checked 31 3757572095 = true := join 31 3757572095 (by decide +kernel) v7515144190 v7515144191
theorem v1878786047 : checked 30 1878786047 = true := join 30 1878786047 (by decide +kernel) v3757572094 v3757572095
theorem v939393023 : checked 29 939393023 = true := join 29 939393023 (by decide +kernel) v1878786046 v1878786047
theorem v469696511 : checked 28 469696511 = true := join 28 469696511 (by decide +kernel) v939393022 v939393023
theorem v234848255 : checked 27 234848255 = true := join 27 234848255 (by decide +kernel) v469696510 v469696511
theorem v117424127 : checked 26 117424127 = true := join 26 117424127 (by decide +kernel) v234848254 v234848255
theorem v58712063 : checked 25 58712063 = true := join 25 58712063 (by decide +kernel) v117424126 v117424127
theorem v29356031 : checked 24 29356031 = true := join 24 29356031 (by decide +kernel) v58712062 v58712063
theorem v14678015 : checked 23 14678015 = true := join 23 14678015 (by decide +kernel) v29356030 v29356031
theorem v7339007 : checked 22 7339007 = true := join 22 7339007 (by decide +kernel) v14678014 v14678015
theorem v3669503 : checked 21 3669503 = true := join 21 3669503 (by decide +kernel) v7339006 v7339007
theorem v1834751 : checked 20 1834751 = true := join 20 1834751 (by decide +kernel) v3669502 v3669503
theorem v917375 : checked 19 917375 = true := join 19 917375 (by decide +kernel) v1834750 v1834751
theorem v458687 : checked 18 458687 = true := join 18 458687 (by decide +kernel) v917374 v917375
theorem v229343 : checked 17 229343 = true := join 17 229343 (by decide +kernel) v458686 v458687
theorem v114671 : checked 16 114671 = true := join 16 114671 (by decide +kernel) v229342 v229343
theorem v57335 : checked 15 57335 = true := join 15 57335 (by decide +kernel) v114670 v114671
theorem v28667 : checked 14 28667 = true := join 14 28667 (by decide +kernel) v57334 v57335
theorem v14333 : checked 13 14333 = true := join 13 14333 (by decide +kernel) v28666 v28667
theorem v7166 : checked 12 7166 = true := join 12 7166 (by decide +kernel) v14332 v14333

end Erdos789

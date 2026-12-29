import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v1073741812 : checked 29 1073741812 = true := by decide +kernel
theorem v2147483626 : checked 30 2147483626 = true := by decide +kernel
theorem v4294967254 : checked 31 4294967254 = true := by decide +kernel
theorem v8589934510 : checked 32 8589934510 = true := by decide +kernel
theorem v17179869022 : checked 33 17179869022 = true := by decide +kernel
theorem v34359738046 : checked 34 34359738046 = true := by decide +kernel
theorem v68719476094 : checked 35 68719476094 = true := by decide +kernel
theorem v137438952190 : checked 36 137438952190 = true := by decide +kernel
theorem v274877904382 : checked 37 274877904382 = true := by decide +kernel
theorem v549755808766 : checked 38 549755808766 = true := by decide +kernel
theorem v1099511617534 : checked 39 1099511617534 = true := by decide +kernel
theorem v1099511617535 : checked 39 1099511617535 = true := by decide +kernel
theorem v549755808767 : checked 38 549755808767 = true := join 38 549755808767 (by decide +kernel) v1099511617534 v1099511617535
theorem v274877904383 : checked 37 274877904383 = true := join 37 274877904383 (by decide +kernel) v549755808766 v549755808767
theorem v137438952191 : checked 36 137438952191 = true := join 36 137438952191 (by decide +kernel) v274877904382 v274877904383
theorem v68719476095 : checked 35 68719476095 = true := join 35 68719476095 (by decide +kernel) v137438952190 v137438952191
theorem v34359738047 : checked 34 34359738047 = true := join 34 34359738047 (by decide +kernel) v68719476094 v68719476095
theorem v17179869023 : checked 33 17179869023 = true := join 33 17179869023 (by decide +kernel) v34359738046 v34359738047
theorem v8589934511 : checked 32 8589934511 = true := join 32 8589934511 (by decide +kernel) v17179869022 v17179869023
theorem v4294967255 : checked 31 4294967255 = true := join 31 4294967255 (by decide +kernel) v8589934510 v8589934511
theorem v2147483627 : checked 30 2147483627 = true := join 30 2147483627 (by decide +kernel) v4294967254 v4294967255
theorem v1073741813 : checked 29 1073741813 = true := join 29 1073741813 (by decide +kernel) v2147483626 v2147483627
theorem v536870906 : checked 28 536870906 = true := join 28 536870906 (by decide +kernel) v1073741812 v1073741813
theorem v2147483628 : checked 30 2147483628 = true := by decide +kernel
theorem v4294967258 : checked 31 4294967258 = true := by decide +kernel
theorem v8589934518 : checked 32 8589934518 = true := by decide +kernel
theorem v17179869038 : checked 33 17179869038 = true := by decide +kernel
theorem v34359738078 : checked 34 34359738078 = true := by decide +kernel
theorem v68719476158 : checked 35 68719476158 = true := by decide +kernel
theorem v137438952318 : checked 36 137438952318 = true := by decide +kernel
theorem v274877904638 : checked 37 274877904638 = true := by decide +kernel
theorem v549755809278 : checked 38 549755809278 = true := by decide +kernel
theorem v1099511618558 : checked 39 1099511618558 = true := by decide +kernel
theorem v2199023237118 : checked 40 2199023237118 = true := by decide +kernel
theorem v4398046474238 : checked 41 4398046474238 = true := by decide +kernel
theorem v4398046474239 : checked 41 4398046474239 = true := by decide +kernel
theorem v2199023237119 : checked 40 2199023237119 = true := join 40 2199023237119 (by decide +kernel) v4398046474238 v4398046474239
theorem v1099511618559 : checked 39 1099511618559 = true := join 39 1099511618559 (by decide +kernel) v2199023237118 v2199023237119
theorem v549755809279 : checked 38 549755809279 = true := join 38 549755809279 (by decide +kernel) v1099511618558 v1099511618559
theorem v274877904639 : checked 37 274877904639 = true := join 37 274877904639 (by decide +kernel) v549755809278 v549755809279
theorem v137438952319 : checked 36 137438952319 = true := join 36 137438952319 (by decide +kernel) v274877904638 v274877904639
theorem v68719476159 : checked 35 68719476159 = true := join 35 68719476159 (by decide +kernel) v137438952318 v137438952319
theorem v34359738079 : checked 34 34359738079 = true := join 34 34359738079 (by decide +kernel) v68719476158 v68719476159
theorem v17179869039 : checked 33 17179869039 = true := join 33 17179869039 (by decide +kernel) v34359738078 v34359738079
theorem v8589934519 : checked 32 8589934519 = true := join 32 8589934519 (by decide +kernel) v17179869038 v17179869039
theorem v4294967259 : checked 31 4294967259 = true := join 31 4294967259 (by decide +kernel) v8589934518 v8589934519
theorem v2147483629 : checked 30 2147483629 = true := join 30 2147483629 (by decide +kernel) v4294967258 v4294967259
theorem v1073741814 : checked 29 1073741814 = true := join 29 1073741814 (by decide +kernel) v2147483628 v2147483629
theorem v4294967260 : checked 31 4294967260 = true := by decide +kernel
theorem v8589934522 : checked 32 8589934522 = true := by decide +kernel
theorem v17179869046 : checked 33 17179869046 = true := by decide +kernel
theorem v34359738094 : checked 34 34359738094 = true := by decide +kernel
theorem v68719476190 : checked 35 68719476190 = true := by decide +kernel
theorem v137438952382 : checked 36 137438952382 = true := by decide +kernel
theorem v274877904766 : checked 37 274877904766 = true := by decide +kernel
theorem v549755809534 : checked 38 549755809534 = true := by decide +kernel
theorem v1099511619070 : checked 39 1099511619070 = true := by decide +kernel
theorem v2199023238142 : checked 40 2199023238142 = true := by decide +kernel
theorem v2199023238143 : checked 40 2199023238143 = true := by decide +kernel
theorem v1099511619071 : checked 39 1099511619071 = true := join 39 1099511619071 (by decide +kernel) v2199023238142 v2199023238143
theorem v549755809535 : checked 38 549755809535 = true := join 38 549755809535 (by decide +kernel) v1099511619070 v1099511619071
theorem v274877904767 : checked 37 274877904767 = true := join 37 274877904767 (by decide +kernel) v549755809534 v549755809535
theorem v137438952383 : checked 36 137438952383 = true := join 36 137438952383 (by decide +kernel) v274877904766 v274877904767
theorem v68719476191 : checked 35 68719476191 = true := join 35 68719476191 (by decide +kernel) v137438952382 v137438952383
theorem v34359738095 : checked 34 34359738095 = true := join 34 34359738095 (by decide +kernel) v68719476190 v68719476191
theorem v17179869047 : checked 33 17179869047 = true := join 33 17179869047 (by decide +kernel) v34359738094 v34359738095
theorem v8589934523 : checked 32 8589934523 = true := join 32 8589934523 (by decide +kernel) v17179869046 v17179869047
theorem v4294967261 : checked 31 4294967261 = true := join 31 4294967261 (by decide +kernel) v8589934522 v8589934523
theorem v2147483630 : checked 30 2147483630 = true := join 30 2147483630 (by decide +kernel) v4294967260 v4294967261
theorem v8589934524 : checked 32 8589934524 = true := by decide +kernel
theorem v17179869050 : checked 33 17179869050 = true := by decide +kernel
theorem v34359738102 : checked 34 34359738102 = true := by decide +kernel
theorem v68719476206 : checked 35 68719476206 = true := by decide +kernel
theorem v137438952414 : checked 36 137438952414 = true := by decide +kernel
theorem v274877904830 : checked 37 274877904830 = true := by decide +kernel
theorem v549755809662 : checked 38 549755809662 = true := by decide +kernel
theorem v1099511619326 : checked 39 1099511619326 = true := by decide +kernel
theorem v2199023238654 : checked 40 2199023238654 = true := by decide +kernel
theorem v2199023238655 : checked 40 2199023238655 = true := by decide +kernel
theorem v1099511619327 : checked 39 1099511619327 = true := join 39 1099511619327 (by decide +kernel) v2199023238654 v2199023238655
theorem v549755809663 : checked 38 549755809663 = true := join 38 549755809663 (by decide +kernel) v1099511619326 v1099511619327
theorem v274877904831 : checked 37 274877904831 = true := join 37 274877904831 (by decide +kernel) v549755809662 v549755809663
theorem v137438952415 : checked 36 137438952415 = true := join 36 137438952415 (by decide +kernel) v274877904830 v274877904831
theorem v68719476207 : checked 35 68719476207 = true := join 35 68719476207 (by decide +kernel) v137438952414 v137438952415
theorem v34359738103 : checked 34 34359738103 = true := join 34 34359738103 (by decide +kernel) v68719476206 v68719476207
theorem v17179869051 : checked 33 17179869051 = true := join 33 17179869051 (by decide +kernel) v34359738102 v34359738103
theorem v8589934525 : checked 32 8589934525 = true := join 32 8589934525 (by decide +kernel) v17179869050 v17179869051
theorem v4294967262 : checked 31 4294967262 = true := join 31 4294967262 (by decide +kernel) v8589934524 v8589934525
theorem v17179869052 : checked 33 17179869052 = true := by decide +kernel
theorem v34359738106 : checked 34 34359738106 = true := by decide +kernel
theorem v68719476214 : checked 35 68719476214 = true := by decide +kernel
theorem v137438952430 : checked 36 137438952430 = true := by decide +kernel
theorem v274877904862 : checked 37 274877904862 = true := by decide +kernel
theorem v549755809726 : checked 38 549755809726 = true := by decide +kernel
theorem v1099511619454 : checked 39 1099511619454 = true := by decide +kernel
theorem v2199023238910 : checked 40 2199023238910 = true := by decide +kernel
theorem v2199023238911 : checked 40 2199023238911 = true := by decide +kernel
theorem v1099511619455 : checked 39 1099511619455 = true := join 39 1099511619455 (by decide +kernel) v2199023238910 v2199023238911
theorem v549755809727 : checked 38 549755809727 = true := join 38 549755809727 (by decide +kernel) v1099511619454 v1099511619455
theorem v274877904863 : checked 37 274877904863 = true := join 37 274877904863 (by decide +kernel) v549755809726 v549755809727
theorem v137438952431 : checked 36 137438952431 = true := join 36 137438952431 (by decide +kernel) v274877904862 v274877904863
theorem v68719476215 : checked 35 68719476215 = true := join 35 68719476215 (by decide +kernel) v137438952430 v137438952431
theorem v34359738107 : checked 34 34359738107 = true := join 34 34359738107 (by decide +kernel) v68719476214 v68719476215
theorem v17179869053 : checked 33 17179869053 = true := join 33 17179869053 (by decide +kernel) v34359738106 v34359738107
theorem v8589934526 : checked 32 8589934526 = true := join 32 8589934526 (by decide +kernel) v17179869052 v17179869053
theorem v34359738108 : checked 34 34359738108 = true := by decide +kernel
theorem v68719476218 : checked 35 68719476218 = true := by decide +kernel
theorem v137438952438 : checked 36 137438952438 = true := by decide +kernel
theorem v274877904878 : checked 37 274877904878 = true := by decide +kernel
theorem v549755809758 : checked 38 549755809758 = true := by decide +kernel
theorem v1099511619518 : checked 39 1099511619518 = true := by decide +kernel
theorem v2199023239038 : checked 40 2199023239038 = true := by decide +kernel
theorem v4398046478078 : checked 41 4398046478078 = true := by decide +kernel
theorem v8796092956158 : checked 42 8796092956158 = true := by decide +kernel
theorem v8796092956159 : checked 42 8796092956159 = true := by decide +kernel
theorem v4398046478079 : checked 41 4398046478079 = true := join 41 4398046478079 (by decide +kernel) v8796092956158 v8796092956159
theorem v2199023239039 : checked 40 2199023239039 = true := join 40 2199023239039 (by decide +kernel) v4398046478078 v4398046478079
theorem v1099511619519 : checked 39 1099511619519 = true := join 39 1099511619519 (by decide +kernel) v2199023239038 v2199023239039
theorem v549755809759 : checked 38 549755809759 = true := join 38 549755809759 (by decide +kernel) v1099511619518 v1099511619519
theorem v274877904879 : checked 37 274877904879 = true := join 37 274877904879 (by decide +kernel) v549755809758 v549755809759
theorem v137438952439 : checked 36 137438952439 = true := join 36 137438952439 (by decide +kernel) v274877904878 v274877904879
theorem v68719476219 : checked 35 68719476219 = true := join 35 68719476219 (by decide +kernel) v137438952438 v137438952439
theorem v34359738109 : checked 34 34359738109 = true := join 34 34359738109 (by decide +kernel) v68719476218 v68719476219
theorem v17179869054 : checked 33 17179869054 = true := join 33 17179869054 (by decide +kernel) v34359738108 v34359738109
theorem v68719476220 : checked 35 68719476220 = true := by decide +kernel
theorem v137438952442 : checked 36 137438952442 = true := by decide +kernel
theorem v274877904886 : checked 37 274877904886 = true := by decide +kernel
theorem v549755809774 : checked 38 549755809774 = true := by decide +kernel
theorem v1099511619550 : checked 39 1099511619550 = true := by decide +kernel
theorem v2199023239102 : checked 40 2199023239102 = true := by decide +kernel
theorem v4398046478206 : checked 41 4398046478206 = true := by decide +kernel
theorem v4398046478207 : checked 41 4398046478207 = true := by decide +kernel
theorem v2199023239103 : checked 40 2199023239103 = true := join 40 2199023239103 (by decide +kernel) v4398046478206 v4398046478207
theorem v1099511619551 : checked 39 1099511619551 = true := join 39 1099511619551 (by decide +kernel) v2199023239102 v2199023239103
theorem v549755809775 : checked 38 549755809775 = true := join 38 549755809775 (by decide +kernel) v1099511619550 v1099511619551
theorem v274877904887 : checked 37 274877904887 = true := join 37 274877904887 (by decide +kernel) v549755809774 v549755809775
theorem v137438952443 : checked 36 137438952443 = true := join 36 137438952443 (by decide +kernel) v274877904886 v274877904887
theorem v68719476221 : checked 35 68719476221 = true := join 35 68719476221 (by decide +kernel) v137438952442 v137438952443
theorem v34359738110 : checked 34 34359738110 = true := join 34 34359738110 (by decide +kernel) v68719476220 v68719476221
theorem v137438952444 : checked 36 137438952444 = true := by decide +kernel
theorem v274877904890 : checked 37 274877904890 = true := by decide +kernel
theorem v549755809782 : checked 38 549755809782 = true := by decide +kernel
theorem v1099511619566 : checked 39 1099511619566 = true := by decide +kernel
theorem v2199023239134 : checked 40 2199023239134 = true := by decide +kernel
theorem v4398046478270 : checked 41 4398046478270 = true := by decide +kernel
theorem v8796092956542 : checked 42 8796092956542 = true := by decide +kernel
theorem v8796092956543 : checked 42 8796092956543 = true := by decide +kernel
theorem v4398046478271 : checked 41 4398046478271 = true := join 41 4398046478271 (by decide +kernel) v8796092956542 v8796092956543
theorem v2199023239135 : checked 40 2199023239135 = true := join 40 2199023239135 (by decide +kernel) v4398046478270 v4398046478271
theorem v1099511619567 : checked 39 1099511619567 = true := join 39 1099511619567 (by decide +kernel) v2199023239134 v2199023239135
theorem v549755809783 : checked 38 549755809783 = true := join 38 549755809783 (by decide +kernel) v1099511619566 v1099511619567
theorem v274877904891 : checked 37 274877904891 = true := join 37 274877904891 (by decide +kernel) v549755809782 v549755809783
theorem v137438952445 : checked 36 137438952445 = true := join 36 137438952445 (by decide +kernel) v274877904890 v274877904891
theorem v68719476222 : checked 35 68719476222 = true := join 35 68719476222 (by decide +kernel) v137438952444 v137438952445
theorem v274877904892 : checked 37 274877904892 = true := by decide +kernel
theorem v549755809786 : checked 38 549755809786 = true := by decide +kernel
theorem v1099511619574 : checked 39 1099511619574 = true := by decide +kernel
theorem v2199023239150 : checked 40 2199023239150 = true := by decide +kernel
theorem v2199023239151 : checked 40 2199023239151 = true := by decide +kernel
theorem v1099511619575 : checked 39 1099511619575 = true := join 39 1099511619575 (by decide +kernel) v2199023239150 v2199023239151
theorem v549755809787 : checked 38 549755809787 = true := join 38 549755809787 (by decide +kernel) v1099511619574 v1099511619575
theorem v274877904893 : checked 37 274877904893 = true := join 37 274877904893 (by decide +kernel) v549755809786 v549755809787
theorem v137438952446 : checked 36 137438952446 = true := join 36 137438952446 (by decide +kernel) v274877904892 v274877904893
theorem v549755809788 : checked 38 549755809788 = true := by decide +kernel
theorem v1099511619578 : checked 39 1099511619578 = true := by decide +kernel
theorem v2199023239158 : checked 40 2199023239158 = true := by decide +kernel
theorem v4398046478318 : checked 41 4398046478318 = true := by decide +kernel
theorem v4398046478319 : checked 41 4398046478319 = true := by decide +kernel
theorem v2199023239159 : checked 40 2199023239159 = true := join 40 2199023239159 (by decide +kernel) v4398046478318 v4398046478319
theorem v1099511619579 : checked 39 1099511619579 = true := join 39 1099511619579 (by decide +kernel) v2199023239158 v2199023239159
theorem v549755809789 : checked 38 549755809789 = true := join 38 549755809789 (by decide +kernel) v1099511619578 v1099511619579
theorem v274877904894 : checked 37 274877904894 = true := join 37 274877904894 (by decide +kernel) v549755809788 v549755809789
theorem v1099511619580 : checked 39 1099511619580 = true := by decide +kernel
theorem v2199023239162 : checked 40 2199023239162 = true := by decide +kernel
theorem v4398046478326 : checked 41 4398046478326 = true := by decide +kernel
theorem v4398046478327 : checked 41 4398046478327 = true := by decide +kernel
theorem v2199023239163 : checked 40 2199023239163 = true := join 40 2199023239163 (by decide +kernel) v4398046478326 v4398046478327
theorem v1099511619581 : checked 39 1099511619581 = true := join 39 1099511619581 (by decide +kernel) v2199023239162 v2199023239163
theorem v549755809790 : checked 38 549755809790 = true := join 38 549755809790 (by decide +kernel) v1099511619580 v1099511619581
theorem v2199023239164 : checked 40 2199023239164 = true := by decide +kernel
theorem v4398046478330 : checked 41 4398046478330 = true := by decide +kernel
theorem v8796092956662 : checked 42 8796092956662 = true := by decide +kernel
theorem v8796092956663 : checked 42 8796092956663 = true := by decide +kernel
theorem v4398046478331 : checked 41 4398046478331 = true := join 41 4398046478331 (by decide +kernel) v8796092956662 v8796092956663
theorem v2199023239165 : checked 40 2199023239165 = true := join 40 2199023239165 (by decide +kernel) v4398046478330 v4398046478331
theorem v1099511619582 : checked 39 1099511619582 = true := join 39 1099511619582 (by decide +kernel) v2199023239164 v2199023239165
theorem v4398046478332 : checked 41 4398046478332 = true := by decide +kernel
theorem v8796092956666 : checked 42 8796092956666 = true := by decide +kernel
theorem v8796092956667 : checked 42 8796092956667 = true := by decide +kernel
theorem v4398046478333 : checked 41 4398046478333 = true := join 41 4398046478333 (by decide +kernel) v8796092956666 v8796092956667
theorem v2199023239166 : checked 40 2199023239166 = true := join 40 2199023239166 (by decide +kernel) v4398046478332 v4398046478333
theorem v4398046478334 : checked 41 4398046478334 = true := by decide +kernel
theorem v17592185913340 : checked 43 17592185913340 = true := by decide +kernel
theorem v17592185913341 : checked 43 17592185913341 = true := by decide +kernel
theorem v8796092956670 : checked 42 8796092956670 = true := join 42 8796092956670 (by decide +kernel) v17592185913340 v17592185913341
theorem v17592185913342 : checked 43 17592185913342 = true := by decide +kernel
theorem v35184371826686 : checked 44 35184371826686 = true := by decide +kernel
theorem v70368743653374 : checked 45 70368743653374 = true := by decide +kernel
theorem v140737487306750 : checked 46 140737487306750 = true := by decide +kernel
theorem v281474974613502 : checked 47 281474974613502 = true := by decide +kernel
theorem v562949949227006 : checked 48 562949949227006 = true := by decide +kernel
theorem v1125899898454014 : checked 49 1125899898454014 = true := by decide +kernel
theorem v2251799796908030 : checked 50 2251799796908030 = true := by decide +kernel
theorem v4503599593816062 : checked 51 4503599593816062 = true := by decide +kernel
theorem v9007199187632126 : checked 52 9007199187632126 = true := by decide +kernel
theorem v18014398375264254 : checked 53 18014398375264254 = true := by decide +kernel
theorem v18014398375264255 : checked 53 18014398375264255 = true := by decide +kernel
theorem v9007199187632127 : checked 52 9007199187632127 = true := join 52 9007199187632127 (by decide +kernel) v18014398375264254 v18014398375264255
theorem v4503599593816063 : checked 51 4503599593816063 = true := join 51 4503599593816063 (by decide +kernel) v9007199187632126 v9007199187632127
theorem v2251799796908031 : checked 50 2251799796908031 = true := join 50 2251799796908031 (by decide +kernel) v4503599593816062 v4503599593816063
theorem v1125899898454015 : checked 49 1125899898454015 = true := join 49 1125899898454015 (by decide +kernel) v2251799796908030 v2251799796908031
theorem v562949949227007 : checked 48 562949949227007 = true := join 48 562949949227007 (by decide +kernel) v1125899898454014 v1125899898454015
theorem v281474974613503 : checked 47 281474974613503 = true := join 47 281474974613503 (by decide +kernel) v562949949227006 v562949949227007
theorem v140737487306751 : checked 46 140737487306751 = true := join 46 140737487306751 (by decide +kernel) v281474974613502 v281474974613503
theorem v70368743653375 : checked 45 70368743653375 = true := join 45 70368743653375 (by decide +kernel) v140737487306750 v140737487306751
theorem v35184371826687 : checked 44 35184371826687 = true := join 44 35184371826687 (by decide +kernel) v70368743653374 v70368743653375
theorem v17592185913343 : checked 43 17592185913343 = true := join 43 17592185913343 (by decide +kernel) v35184371826686 v35184371826687
theorem v8796092956671 : checked 42 8796092956671 = true := join 42 8796092956671 (by decide +kernel) v17592185913342 v17592185913343
theorem v4398046478335 : checked 41 4398046478335 = true := join 41 4398046478335 (by decide +kernel) v8796092956670 v8796092956671
theorem v2199023239167 : checked 40 2199023239167 = true := join 40 2199023239167 (by decide +kernel) v4398046478334 v4398046478335
theorem v1099511619583 : checked 39 1099511619583 = true := join 39 1099511619583 (by decide +kernel) v2199023239166 v2199023239167
theorem v549755809791 : checked 38 549755809791 = true := join 38 549755809791 (by decide +kernel) v1099511619582 v1099511619583
theorem v274877904895 : checked 37 274877904895 = true := join 37 274877904895 (by decide +kernel) v549755809790 v549755809791
theorem v137438952447 : checked 36 137438952447 = true := join 36 137438952447 (by decide +kernel) v274877904894 v274877904895
theorem v68719476223 : checked 35 68719476223 = true := join 35 68719476223 (by decide +kernel) v137438952446 v137438952447
theorem v34359738111 : checked 34 34359738111 = true := join 34 34359738111 (by decide +kernel) v68719476222 v68719476223
theorem v17179869055 : checked 33 17179869055 = true := join 33 17179869055 (by decide +kernel) v34359738110 v34359738111
theorem v8589934527 : checked 32 8589934527 = true := join 32 8589934527 (by decide +kernel) v17179869054 v17179869055
theorem v4294967263 : checked 31 4294967263 = true := join 31 4294967263 (by decide +kernel) v8589934526 v8589934527
theorem v2147483631 : checked 30 2147483631 = true := join 30 2147483631 (by decide +kernel) v4294967262 v4294967263
theorem v1073741815 : checked 29 1073741815 = true := join 29 1073741815 (by decide +kernel) v2147483630 v2147483631
theorem v536870907 : checked 28 536870907 = true := join 28 536870907 (by decide +kernel) v1073741814 v1073741815
theorem v268435453 : checked 27 268435453 = true := join 27 268435453 (by decide +kernel) v536870906 v536870907
theorem v1073741816 : checked 29 1073741816 = true := by decide +kernel
theorem v2147483634 : checked 30 2147483634 = true := by decide +kernel
theorem v4294967270 : checked 31 4294967270 = true := by decide +kernel
theorem v8589934542 : checked 32 8589934542 = true := by decide +kernel
theorem v17179869086 : checked 33 17179869086 = true := by decide +kernel
theorem v34359738174 : checked 34 34359738174 = true := by decide +kernel
theorem v68719476350 : checked 35 68719476350 = true := by decide +kernel
theorem v137438952702 : checked 36 137438952702 = true := by decide +kernel
theorem v274877905406 : checked 37 274877905406 = true := by decide +kernel
theorem v549755810814 : checked 38 549755810814 = true := by decide +kernel
theorem v1099511621630 : checked 39 1099511621630 = true := by decide +kernel
theorem v2199023243262 : checked 40 2199023243262 = true := by decide +kernel
theorem v2199023243263 : checked 40 2199023243263 = true := by decide +kernel
theorem v1099511621631 : checked 39 1099511621631 = true := join 39 1099511621631 (by decide +kernel) v2199023243262 v2199023243263
theorem v549755810815 : checked 38 549755810815 = true := join 38 549755810815 (by decide +kernel) v1099511621630 v1099511621631
theorem v274877905407 : checked 37 274877905407 = true := join 37 274877905407 (by decide +kernel) v549755810814 v549755810815
theorem v137438952703 : checked 36 137438952703 = true := join 36 137438952703 (by decide +kernel) v274877905406 v274877905407
theorem v68719476351 : checked 35 68719476351 = true := join 35 68719476351 (by decide +kernel) v137438952702 v137438952703
theorem v34359738175 : checked 34 34359738175 = true := join 34 34359738175 (by decide +kernel) v68719476350 v68719476351
theorem v17179869087 : checked 33 17179869087 = true := join 33 17179869087 (by decide +kernel) v34359738174 v34359738175
theorem v8589934543 : checked 32 8589934543 = true := join 32 8589934543 (by decide +kernel) v17179869086 v17179869087
theorem v4294967271 : checked 31 4294967271 = true := join 31 4294967271 (by decide +kernel) v8589934542 v8589934543
theorem v2147483635 : checked 30 2147483635 = true := join 30 2147483635 (by decide +kernel) v4294967270 v4294967271
theorem v1073741817 : checked 29 1073741817 = true := join 29 1073741817 (by decide +kernel) v2147483634 v2147483635
theorem v536870908 : checked 28 536870908 = true := join 28 536870908 (by decide +kernel) v1073741816 v1073741817

end Erdos789

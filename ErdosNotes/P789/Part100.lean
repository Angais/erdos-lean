import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v1065353212 : checked 29 1065353212 = true := by decide +kernel
theorem v2130706426 : checked 30 2130706426 = true := by decide +kernel
theorem v4261412854 : checked 31 4261412854 = true := by decide +kernel
theorem v8522825710 : checked 32 8522825710 = true := by decide +kernel
theorem v17045651422 : checked 33 17045651422 = true := by decide +kernel
theorem v34091302846 : checked 34 34091302846 = true := by decide +kernel
theorem v68182605694 : checked 35 68182605694 = true := by decide +kernel
theorem v136365211390 : checked 36 136365211390 = true := by decide +kernel
theorem v272730422782 : checked 37 272730422782 = true := by decide +kernel
theorem v545460845566 : checked 38 545460845566 = true := by decide +kernel
theorem v1090921691134 : checked 39 1090921691134 = true := by decide +kernel
theorem v2181843382270 : checked 40 2181843382270 = true := by decide +kernel
theorem v2181843382271 : checked 40 2181843382271 = true := by decide +kernel
theorem v1090921691135 : checked 39 1090921691135 = true := join 39 1090921691135 (by decide +kernel) v2181843382270 v2181843382271
theorem v545460845567 : checked 38 545460845567 = true := join 38 545460845567 (by decide +kernel) v1090921691134 v1090921691135
theorem v272730422783 : checked 37 272730422783 = true := join 37 272730422783 (by decide +kernel) v545460845566 v545460845567
theorem v136365211391 : checked 36 136365211391 = true := join 36 136365211391 (by decide +kernel) v272730422782 v272730422783
theorem v68182605695 : checked 35 68182605695 = true := join 35 68182605695 (by decide +kernel) v136365211390 v136365211391
theorem v34091302847 : checked 34 34091302847 = true := join 34 34091302847 (by decide +kernel) v68182605694 v68182605695
theorem v17045651423 : checked 33 17045651423 = true := join 33 17045651423 (by decide +kernel) v34091302846 v34091302847
theorem v8522825711 : checked 32 8522825711 = true := join 32 8522825711 (by decide +kernel) v17045651422 v17045651423
theorem v4261412855 : checked 31 4261412855 = true := join 31 4261412855 (by decide +kernel) v8522825710 v8522825711
theorem v2130706427 : checked 30 2130706427 = true := join 30 2130706427 (by decide +kernel) v4261412854 v4261412855
theorem v1065353213 : checked 29 1065353213 = true := join 29 1065353213 (by decide +kernel) v2130706426 v2130706427
theorem v532676606 : checked 28 532676606 = true := join 28 532676606 (by decide +kernel) v1065353212 v1065353213
theorem v2130706428 : checked 30 2130706428 = true := by decide +kernel
theorem v4261412858 : checked 31 4261412858 = true := by decide +kernel
theorem v8522825718 : checked 32 8522825718 = true := by decide +kernel
theorem v17045651438 : checked 33 17045651438 = true := by decide +kernel
theorem v34091302878 : checked 34 34091302878 = true := by decide +kernel
theorem v68182605758 : checked 35 68182605758 = true := by decide +kernel
theorem v136365211518 : checked 36 136365211518 = true := by decide +kernel
theorem v272730423038 : checked 37 272730423038 = true := by decide +kernel
theorem v545460846078 : checked 38 545460846078 = true := by decide +kernel
theorem v1090921692158 : checked 39 1090921692158 = true := by decide +kernel
theorem v2181843384318 : checked 40 2181843384318 = true := by decide +kernel
theorem v4363686768638 : checked 41 4363686768638 = true := by decide +kernel
theorem v8727373537278 : checked 42 8727373537278 = true := by decide +kernel
theorem v8727373537279 : checked 42 8727373537279 = true := by decide +kernel
theorem v4363686768639 : checked 41 4363686768639 = true := join 41 4363686768639 (by decide +kernel) v8727373537278 v8727373537279
theorem v2181843384319 : checked 40 2181843384319 = true := join 40 2181843384319 (by decide +kernel) v4363686768638 v4363686768639
theorem v1090921692159 : checked 39 1090921692159 = true := join 39 1090921692159 (by decide +kernel) v2181843384318 v2181843384319
theorem v545460846079 : checked 38 545460846079 = true := join 38 545460846079 (by decide +kernel) v1090921692158 v1090921692159
theorem v272730423039 : checked 37 272730423039 = true := join 37 272730423039 (by decide +kernel) v545460846078 v545460846079
theorem v136365211519 : checked 36 136365211519 = true := join 36 136365211519 (by decide +kernel) v272730423038 v272730423039
theorem v68182605759 : checked 35 68182605759 = true := join 35 68182605759 (by decide +kernel) v136365211518 v136365211519
theorem v34091302879 : checked 34 34091302879 = true := join 34 34091302879 (by decide +kernel) v68182605758 v68182605759
theorem v17045651439 : checked 33 17045651439 = true := join 33 17045651439 (by decide +kernel) v34091302878 v34091302879
theorem v8522825719 : checked 32 8522825719 = true := join 32 8522825719 (by decide +kernel) v17045651438 v17045651439
theorem v4261412859 : checked 31 4261412859 = true := join 31 4261412859 (by decide +kernel) v8522825718 v8522825719
theorem v2130706429 : checked 30 2130706429 = true := join 30 2130706429 (by decide +kernel) v4261412858 v4261412859
theorem v1065353214 : checked 29 1065353214 = true := join 29 1065353214 (by decide +kernel) v2130706428 v2130706429
theorem v4261412860 : checked 31 4261412860 = true := by decide +kernel
theorem v8522825722 : checked 32 8522825722 = true := by decide +kernel
theorem v17045651446 : checked 33 17045651446 = true := by decide +kernel
theorem v34091302894 : checked 34 34091302894 = true := by decide +kernel
theorem v68182605790 : checked 35 68182605790 = true := by decide +kernel
theorem v136365211582 : checked 36 136365211582 = true := by decide +kernel
theorem v272730423166 : checked 37 272730423166 = true := by decide +kernel
theorem v545460846334 : checked 38 545460846334 = true := by decide +kernel
theorem v1090921692670 : checked 39 1090921692670 = true := by decide +kernel
theorem v2181843385342 : checked 40 2181843385342 = true := by decide +kernel
theorem v2181843385343 : checked 40 2181843385343 = true := by decide +kernel
theorem v1090921692671 : checked 39 1090921692671 = true := join 39 1090921692671 (by decide +kernel) v2181843385342 v2181843385343
theorem v545460846335 : checked 38 545460846335 = true := join 38 545460846335 (by decide +kernel) v1090921692670 v1090921692671
theorem v272730423167 : checked 37 272730423167 = true := join 37 272730423167 (by decide +kernel) v545460846334 v545460846335
theorem v136365211583 : checked 36 136365211583 = true := join 36 136365211583 (by decide +kernel) v272730423166 v272730423167
theorem v68182605791 : checked 35 68182605791 = true := join 35 68182605791 (by decide +kernel) v136365211582 v136365211583
theorem v34091302895 : checked 34 34091302895 = true := join 34 34091302895 (by decide +kernel) v68182605790 v68182605791
theorem v17045651447 : checked 33 17045651447 = true := join 33 17045651447 (by decide +kernel) v34091302894 v34091302895
theorem v8522825723 : checked 32 8522825723 = true := join 32 8522825723 (by decide +kernel) v17045651446 v17045651447
theorem v4261412861 : checked 31 4261412861 = true := join 31 4261412861 (by decide +kernel) v8522825722 v8522825723
theorem v2130706430 : checked 30 2130706430 = true := join 30 2130706430 (by decide +kernel) v4261412860 v4261412861
theorem v8522825724 : checked 32 8522825724 = true := by decide +kernel
theorem v17045651450 : checked 33 17045651450 = true := by decide +kernel
theorem v34091302902 : checked 34 34091302902 = true := by decide +kernel
theorem v68182605806 : checked 35 68182605806 = true := by decide +kernel
theorem v136365211614 : checked 36 136365211614 = true := by decide +kernel
theorem v272730423230 : checked 37 272730423230 = true := by decide +kernel
theorem v545460846462 : checked 38 545460846462 = true := by decide +kernel
theorem v1090921692926 : checked 39 1090921692926 = true := by decide +kernel
theorem v2181843385854 : checked 40 2181843385854 = true := by decide +kernel
theorem v4363686771710 : checked 41 4363686771710 = true := by decide +kernel
theorem v8727373543422 : checked 42 8727373543422 = true := by decide +kernel
theorem v8727373543423 : checked 42 8727373543423 = true := by decide +kernel
theorem v4363686771711 : checked 41 4363686771711 = true := join 41 4363686771711 (by decide +kernel) v8727373543422 v8727373543423
theorem v2181843385855 : checked 40 2181843385855 = true := join 40 2181843385855 (by decide +kernel) v4363686771710 v4363686771711
theorem v1090921692927 : checked 39 1090921692927 = true := join 39 1090921692927 (by decide +kernel) v2181843385854 v2181843385855
theorem v545460846463 : checked 38 545460846463 = true := join 38 545460846463 (by decide +kernel) v1090921692926 v1090921692927
theorem v272730423231 : checked 37 272730423231 = true := join 37 272730423231 (by decide +kernel) v545460846462 v545460846463
theorem v136365211615 : checked 36 136365211615 = true := join 36 136365211615 (by decide +kernel) v272730423230 v272730423231
theorem v68182605807 : checked 35 68182605807 = true := join 35 68182605807 (by decide +kernel) v136365211614 v136365211615
theorem v34091302903 : checked 34 34091302903 = true := join 34 34091302903 (by decide +kernel) v68182605806 v68182605807
theorem v17045651451 : checked 33 17045651451 = true := join 33 17045651451 (by decide +kernel) v34091302902 v34091302903
theorem v8522825725 : checked 32 8522825725 = true := join 32 8522825725 (by decide +kernel) v17045651450 v17045651451
theorem v4261412862 : checked 31 4261412862 = true := join 31 4261412862 (by decide +kernel) v8522825724 v8522825725
theorem v17045651452 : checked 33 17045651452 = true := by decide +kernel
theorem v34091302906 : checked 34 34091302906 = true := by decide +kernel
theorem v68182605814 : checked 35 68182605814 = true := by decide +kernel
theorem v136365211630 : checked 36 136365211630 = true := by decide +kernel
theorem v272730423262 : checked 37 272730423262 = true := by decide +kernel
theorem v545460846526 : checked 38 545460846526 = true := by decide +kernel
theorem v1090921693054 : checked 39 1090921693054 = true := by decide +kernel
theorem v1090921693055 : checked 39 1090921693055 = true := by decide +kernel
theorem v545460846527 : checked 38 545460846527 = true := join 38 545460846527 (by decide +kernel) v1090921693054 v1090921693055
theorem v272730423263 : checked 37 272730423263 = true := join 37 272730423263 (by decide +kernel) v545460846526 v545460846527
theorem v136365211631 : checked 36 136365211631 = true := join 36 136365211631 (by decide +kernel) v272730423262 v272730423263
theorem v68182605815 : checked 35 68182605815 = true := join 35 68182605815 (by decide +kernel) v136365211630 v136365211631
theorem v34091302907 : checked 34 34091302907 = true := join 34 34091302907 (by decide +kernel) v68182605814 v68182605815
theorem v17045651453 : checked 33 17045651453 = true := join 33 17045651453 (by decide +kernel) v34091302906 v34091302907
theorem v8522825726 : checked 32 8522825726 = true := join 32 8522825726 (by decide +kernel) v17045651452 v17045651453
theorem v34091302908 : checked 34 34091302908 = true := by decide +kernel
theorem v68182605818 : checked 35 68182605818 = true := by decide +kernel
theorem v136365211638 : checked 36 136365211638 = true := by decide +kernel
theorem v272730423278 : checked 37 272730423278 = true := by decide +kernel
theorem v545460846558 : checked 38 545460846558 = true := by decide +kernel
theorem v1090921693118 : checked 39 1090921693118 = true := by decide +kernel
theorem v2181843386238 : checked 40 2181843386238 = true := by decide +kernel
theorem v4363686772478 : checked 41 4363686772478 = true := by decide +kernel
theorem v4363686772479 : checked 41 4363686772479 = true := by decide +kernel
theorem v2181843386239 : checked 40 2181843386239 = true := join 40 2181843386239 (by decide +kernel) v4363686772478 v4363686772479
theorem v1090921693119 : checked 39 1090921693119 = true := join 39 1090921693119 (by decide +kernel) v2181843386238 v2181843386239
theorem v545460846559 : checked 38 545460846559 = true := join 38 545460846559 (by decide +kernel) v1090921693118 v1090921693119
theorem v272730423279 : checked 37 272730423279 = true := join 37 272730423279 (by decide +kernel) v545460846558 v545460846559
theorem v136365211639 : checked 36 136365211639 = true := join 36 136365211639 (by decide +kernel) v272730423278 v272730423279
theorem v68182605819 : checked 35 68182605819 = true := join 35 68182605819 (by decide +kernel) v136365211638 v136365211639
theorem v34091302909 : checked 34 34091302909 = true := join 34 34091302909 (by decide +kernel) v68182605818 v68182605819
theorem v17045651454 : checked 33 17045651454 = true := join 33 17045651454 (by decide +kernel) v34091302908 v34091302909
theorem v68182605820 : checked 35 68182605820 = true := by decide +kernel
theorem v136365211642 : checked 36 136365211642 = true := by decide +kernel
theorem v272730423286 : checked 37 272730423286 = true := by decide +kernel
theorem v545460846574 : checked 38 545460846574 = true := by decide +kernel
theorem v1090921693150 : checked 39 1090921693150 = true := by decide +kernel
theorem v1090921693151 : checked 39 1090921693151 = true := by decide +kernel
theorem v545460846575 : checked 38 545460846575 = true := join 38 545460846575 (by decide +kernel) v1090921693150 v1090921693151
theorem v272730423287 : checked 37 272730423287 = true := join 37 272730423287 (by decide +kernel) v545460846574 v545460846575
theorem v136365211643 : checked 36 136365211643 = true := join 36 136365211643 (by decide +kernel) v272730423286 v272730423287
theorem v68182605821 : checked 35 68182605821 = true := join 35 68182605821 (by decide +kernel) v136365211642 v136365211643
theorem v34091302910 : checked 34 34091302910 = true := join 34 34091302910 (by decide +kernel) v68182605820 v68182605821
theorem v136365211644 : checked 36 136365211644 = true := by decide +kernel
theorem v272730423290 : checked 37 272730423290 = true := by decide +kernel
theorem v545460846582 : checked 38 545460846582 = true := by decide +kernel
theorem v1090921693166 : checked 39 1090921693166 = true := by decide +kernel
theorem v2181843386334 : checked 40 2181843386334 = true := by decide +kernel
theorem v2181843386335 : checked 40 2181843386335 = true := by decide +kernel
theorem v1090921693167 : checked 39 1090921693167 = true := join 39 1090921693167 (by decide +kernel) v2181843386334 v2181843386335
theorem v545460846583 : checked 38 545460846583 = true := join 38 545460846583 (by decide +kernel) v1090921693166 v1090921693167
theorem v272730423291 : checked 37 272730423291 = true := join 37 272730423291 (by decide +kernel) v545460846582 v545460846583
theorem v136365211645 : checked 36 136365211645 = true := join 36 136365211645 (by decide +kernel) v272730423290 v272730423291
theorem v68182605822 : checked 35 68182605822 = true := join 35 68182605822 (by decide +kernel) v136365211644 v136365211645
theorem v272730423292 : checked 37 272730423292 = true := by decide +kernel
theorem v545460846586 : checked 38 545460846586 = true := by decide +kernel
theorem v1090921693174 : checked 39 1090921693174 = true := by decide +kernel
theorem v1090921693175 : checked 39 1090921693175 = true := by decide +kernel
theorem v545460846587 : checked 38 545460846587 = true := join 38 545460846587 (by decide +kernel) v1090921693174 v1090921693175
theorem v272730423293 : checked 37 272730423293 = true := join 37 272730423293 (by decide +kernel) v545460846586 v545460846587
theorem v136365211646 : checked 36 136365211646 = true := join 36 136365211646 (by decide +kernel) v272730423292 v272730423293
theorem v545460846588 : checked 38 545460846588 = true := by decide +kernel
theorem v1090921693178 : checked 39 1090921693178 = true := by decide +kernel
theorem v2181843386358 : checked 40 2181843386358 = true := by decide +kernel
theorem v4363686772718 : checked 41 4363686772718 = true := by decide +kernel
theorem v4363686772719 : checked 41 4363686772719 = true := by decide +kernel
theorem v2181843386359 : checked 40 2181843386359 = true := join 40 2181843386359 (by decide +kernel) v4363686772718 v4363686772719
theorem v1090921693179 : checked 39 1090921693179 = true := join 39 1090921693179 (by decide +kernel) v2181843386358 v2181843386359
theorem v545460846589 : checked 38 545460846589 = true := join 38 545460846589 (by decide +kernel) v1090921693178 v1090921693179
theorem v272730423294 : checked 37 272730423294 = true := join 37 272730423294 (by decide +kernel) v545460846588 v545460846589
theorem v1090921693180 : checked 39 1090921693180 = true := by decide +kernel
theorem v2181843386362 : checked 40 2181843386362 = true := by decide +kernel
theorem v2181843386363 : checked 40 2181843386363 = true := by decide +kernel
theorem v1090921693181 : checked 39 1090921693181 = true := join 39 1090921693181 (by decide +kernel) v2181843386362 v2181843386363
theorem v545460846590 : checked 38 545460846590 = true := join 38 545460846590 (by decide +kernel) v1090921693180 v1090921693181
theorem v2181843386364 : checked 40 2181843386364 = true := by decide +kernel
theorem v4363686772730 : checked 41 4363686772730 = true := by decide +kernel
theorem v4363686772731 : checked 41 4363686772731 = true := by decide +kernel
theorem v2181843386365 : checked 40 2181843386365 = true := join 40 2181843386365 (by decide +kernel) v4363686772730 v4363686772731
theorem v1090921693182 : checked 39 1090921693182 = true := join 39 1090921693182 (by decide +kernel) v2181843386364 v2181843386365
theorem v4363686772732 : checked 41 4363686772732 = true := by decide +kernel
theorem v8727373545466 : checked 42 8727373545466 = true := by decide +kernel
theorem v8727373545467 : checked 42 8727373545467 = true := by decide +kernel
theorem v4363686772733 : checked 41 4363686772733 = true := join 41 4363686772733 (by decide +kernel) v8727373545466 v8727373545467
theorem v2181843386366 : checked 40 2181843386366 = true := join 40 2181843386366 (by decide +kernel) v4363686772732 v4363686772733
theorem v4363686772734 : checked 41 4363686772734 = true := by decide +kernel
theorem v8727373545470 : checked 42 8727373545470 = true := by decide +kernel
theorem v17454747090942 : checked 43 17454747090942 = true := by decide +kernel
theorem v34909494181886 : checked 44 34909494181886 = true := by decide +kernel
theorem v69818988363774 : checked 45 69818988363774 = true := by decide +kernel
theorem v139637976727550 : checked 46 139637976727550 = true := by decide +kernel
theorem v279275953455102 : checked 47 279275953455102 = true := by decide +kernel
theorem v558551906910206 : checked 48 558551906910206 = true := by decide +kernel
theorem v1117103813820414 : checked 49 1117103813820414 = true := by decide +kernel
theorem v2234207627640830 : checked 50 2234207627640830 = true := by decide +kernel
theorem v4468415255281662 : checked 51 4468415255281662 = true := by decide +kernel
theorem v8936830510563326 : checked 52 8936830510563326 = true := by decide +kernel
theorem v17873661021126654 : checked 53 17873661021126654 = true := by decide +kernel
theorem v17873661021126655 : checked 53 17873661021126655 = true := by decide +kernel
theorem v8936830510563327 : checked 52 8936830510563327 = true := join 52 8936830510563327 (by decide +kernel) v17873661021126654 v17873661021126655
theorem v4468415255281663 : checked 51 4468415255281663 = true := join 51 4468415255281663 (by decide +kernel) v8936830510563326 v8936830510563327
theorem v2234207627640831 : checked 50 2234207627640831 = true := join 50 2234207627640831 (by decide +kernel) v4468415255281662 v4468415255281663
theorem v1117103813820415 : checked 49 1117103813820415 = true := join 49 1117103813820415 (by decide +kernel) v2234207627640830 v2234207627640831
theorem v558551906910207 : checked 48 558551906910207 = true := join 48 558551906910207 (by decide +kernel) v1117103813820414 v1117103813820415
theorem v279275953455103 : checked 47 279275953455103 = true := join 47 279275953455103 (by decide +kernel) v558551906910206 v558551906910207
theorem v139637976727551 : checked 46 139637976727551 = true := join 46 139637976727551 (by decide +kernel) v279275953455102 v279275953455103
theorem v69818988363775 : checked 45 69818988363775 = true := join 45 69818988363775 (by decide +kernel) v139637976727550 v139637976727551
theorem v34909494181887 : checked 44 34909494181887 = true := join 44 34909494181887 (by decide +kernel) v69818988363774 v69818988363775
theorem v17454747090943 : checked 43 17454747090943 = true := join 43 17454747090943 (by decide +kernel) v34909494181886 v34909494181887
theorem v8727373545471 : checked 42 8727373545471 = true := join 42 8727373545471 (by decide +kernel) v17454747090942 v17454747090943
theorem v4363686772735 : checked 41 4363686772735 = true := join 41 4363686772735 (by decide +kernel) v8727373545470 v8727373545471
theorem v2181843386367 : checked 40 2181843386367 = true := join 40 2181843386367 (by decide +kernel) v4363686772734 v4363686772735
theorem v1090921693183 : checked 39 1090921693183 = true := join 39 1090921693183 (by decide +kernel) v2181843386366 v2181843386367
theorem v545460846591 : checked 38 545460846591 = true := join 38 545460846591 (by decide +kernel) v1090921693182 v1090921693183
theorem v272730423295 : checked 37 272730423295 = true := join 37 272730423295 (by decide +kernel) v545460846590 v545460846591
theorem v136365211647 : checked 36 136365211647 = true := join 36 136365211647 (by decide +kernel) v272730423294 v272730423295
theorem v68182605823 : checked 35 68182605823 = true := join 35 68182605823 (by decide +kernel) v136365211646 v136365211647
theorem v34091302911 : checked 34 34091302911 = true := join 34 34091302911 (by decide +kernel) v68182605822 v68182605823
theorem v17045651455 : checked 33 17045651455 = true := join 33 17045651455 (by decide +kernel) v34091302910 v34091302911
theorem v8522825727 : checked 32 8522825727 = true := join 32 8522825727 (by decide +kernel) v17045651454 v17045651455
theorem v4261412863 : checked 31 4261412863 = true := join 31 4261412863 (by decide +kernel) v8522825726 v8522825727
theorem v2130706431 : checked 30 2130706431 = true := join 30 2130706431 (by decide +kernel) v4261412862 v4261412863
theorem v1065353215 : checked 29 1065353215 = true := join 29 1065353215 (by decide +kernel) v2130706430 v2130706431
theorem v532676607 : checked 28 532676607 = true := join 28 532676607 (by decide +kernel) v1065353214 v1065353215
theorem v266338303 : checked 27 266338303 = true := join 27 266338303 (by decide +kernel) v532676606 v532676607

end Erdos789

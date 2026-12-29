import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v13820 : checked 13 13820 = true := by decide +kernel
theorem v27642 : checked 14 27642 = true := by decide +kernel
theorem v55286 : checked 15 55286 = true := by decide +kernel
theorem v110574 : checked 16 110574 = true := by decide +kernel
theorem v221150 : checked 17 221150 = true := by decide +kernel
theorem v442302 : checked 18 442302 = true := by decide +kernel
theorem v884606 : checked 19 884606 = true := by decide +kernel
theorem v1769214 : checked 20 1769214 = true := by decide +kernel
theorem v3538430 : checked 21 3538430 = true := by decide +kernel
theorem v7076862 : checked 22 7076862 = true := by decide +kernel
theorem v14153726 : checked 23 14153726 = true := by decide +kernel
theorem v14153727 : checked 23 14153727 = true := by decide +kernel
theorem v7076863 : checked 22 7076863 = true := join 22 7076863 (by decide +kernel) v14153726 v14153727
theorem v3538431 : checked 21 3538431 = true := join 21 3538431 (by decide +kernel) v7076862 v7076863
theorem v1769215 : checked 20 1769215 = true := join 20 1769215 (by decide +kernel) v3538430 v3538431
theorem v884607 : checked 19 884607 = true := join 19 884607 (by decide +kernel) v1769214 v1769215
theorem v442303 : checked 18 442303 = true := join 18 442303 (by decide +kernel) v884606 v884607
theorem v221151 : checked 17 221151 = true := join 17 221151 (by decide +kernel) v442302 v442303
theorem v110575 : checked 16 110575 = true := join 16 110575 (by decide +kernel) v221150 v221151
theorem v55287 : checked 15 55287 = true := join 15 55287 (by decide +kernel) v110574 v110575
theorem v27643 : checked 14 27643 = true := join 14 27643 (by decide +kernel) v55286 v55287
theorem v13821 : checked 13 13821 = true := join 13 13821 (by decide +kernel) v27642 v27643
theorem v6910 : checked 12 6910 = true := join 12 6910 (by decide +kernel) v13820 v13821
theorem v27644 : checked 14 27644 = true := by decide +kernel
theorem v55290 : checked 15 55290 = true := by decide +kernel
theorem v110582 : checked 16 110582 = true := by decide +kernel
theorem v221166 : checked 17 221166 = true := by decide +kernel
theorem v442334 : checked 18 442334 = true := by decide +kernel
theorem v884670 : checked 19 884670 = true := by decide +kernel
theorem v1769342 : checked 20 1769342 = true := by decide +kernel
theorem v3538686 : checked 21 3538686 = true := by decide +kernel
theorem v7077374 : checked 22 7077374 = true := by decide +kernel
theorem v14154750 : checked 23 14154750 = true := by decide +kernel
theorem v28309502 : checked 24 28309502 = true := by decide +kernel
theorem v56619006 : checked 25 56619006 = true := by decide +kernel
theorem v113238014 : checked 26 113238014 = true := by decide +kernel
theorem v113238015 : checked 26 113238015 = true := by decide +kernel
theorem v56619007 : checked 25 56619007 = true := join 25 56619007 (by decide +kernel) v113238014 v113238015
theorem v28309503 : checked 24 28309503 = true := join 24 28309503 (by decide +kernel) v56619006 v56619007
theorem v14154751 : checked 23 14154751 = true := join 23 14154751 (by decide +kernel) v28309502 v28309503
theorem v7077375 : checked 22 7077375 = true := join 22 7077375 (by decide +kernel) v14154750 v14154751
theorem v3538687 : checked 21 3538687 = true := join 21 3538687 (by decide +kernel) v7077374 v7077375
theorem v1769343 : checked 20 1769343 = true := join 20 1769343 (by decide +kernel) v3538686 v3538687
theorem v884671 : checked 19 884671 = true := join 19 884671 (by decide +kernel) v1769342 v1769343
theorem v442335 : checked 18 442335 = true := join 18 442335 (by decide +kernel) v884670 v884671
theorem v221167 : checked 17 221167 = true := join 17 221167 (by decide +kernel) v442334 v442335
theorem v110583 : checked 16 110583 = true := join 16 110583 (by decide +kernel) v221166 v221167
theorem v55291 : checked 15 55291 = true := join 15 55291 (by decide +kernel) v110582 v110583
theorem v27645 : checked 14 27645 = true := join 14 27645 (by decide +kernel) v55290 v55291
theorem v13822 : checked 13 13822 = true := join 13 13822 (by decide +kernel) v27644 v27645
theorem v55292 : checked 15 55292 = true := by decide +kernel
theorem v110586 : checked 16 110586 = true := by decide +kernel
theorem v221174 : checked 17 221174 = true := by decide +kernel
theorem v442350 : checked 18 442350 = true := by decide +kernel
theorem v884702 : checked 19 884702 = true := by decide +kernel
theorem v1769406 : checked 20 1769406 = true := by decide +kernel
theorem v3538814 : checked 21 3538814 = true := by decide +kernel
theorem v7077630 : checked 22 7077630 = true := by decide +kernel
theorem v14155262 : checked 23 14155262 = true := by decide +kernel
theorem v28310526 : checked 24 28310526 = true := by decide +kernel
theorem v56621054 : checked 25 56621054 = true := by decide +kernel
theorem v113242110 : checked 26 113242110 = true := by decide +kernel
theorem v226484222 : checked 27 226484222 = true := by decide +kernel
theorem v452968446 : checked 28 452968446 = true := by decide +kernel
theorem v452968447 : checked 28 452968447 = true := by decide +kernel
theorem v226484223 : checked 27 226484223 = true := join 27 226484223 (by decide +kernel) v452968446 v452968447
theorem v113242111 : checked 26 113242111 = true := join 26 113242111 (by decide +kernel) v226484222 v226484223
theorem v56621055 : checked 25 56621055 = true := join 25 56621055 (by decide +kernel) v113242110 v113242111
theorem v28310527 : checked 24 28310527 = true := join 24 28310527 (by decide +kernel) v56621054 v56621055
theorem v14155263 : checked 23 14155263 = true := join 23 14155263 (by decide +kernel) v28310526 v28310527
theorem v7077631 : checked 22 7077631 = true := join 22 7077631 (by decide +kernel) v14155262 v14155263
theorem v3538815 : checked 21 3538815 = true := join 21 3538815 (by decide +kernel) v7077630 v7077631
theorem v1769407 : checked 20 1769407 = true := join 20 1769407 (by decide +kernel) v3538814 v3538815
theorem v884703 : checked 19 884703 = true := join 19 884703 (by decide +kernel) v1769406 v1769407
theorem v442351 : checked 18 442351 = true := join 18 442351 (by decide +kernel) v884702 v884703
theorem v221175 : checked 17 221175 = true := join 17 221175 (by decide +kernel) v442350 v442351
theorem v110587 : checked 16 110587 = true := join 16 110587 (by decide +kernel) v221174 v221175
theorem v55293 : checked 15 55293 = true := join 15 55293 (by decide +kernel) v110586 v110587
theorem v27646 : checked 14 27646 = true := join 14 27646 (by decide +kernel) v55292 v55293
theorem v110588 : checked 16 110588 = true := by decide +kernel
theorem v221178 : checked 17 221178 = true := by decide +kernel
theorem v442358 : checked 18 442358 = true := by decide +kernel
theorem v884718 : checked 19 884718 = true := by decide +kernel
theorem v1769438 : checked 20 1769438 = true := by decide +kernel
theorem v3538878 : checked 21 3538878 = true := by decide +kernel
theorem v7077758 : checked 22 7077758 = true := by decide +kernel
theorem v14155518 : checked 23 14155518 = true := by decide +kernel
theorem v28311038 : checked 24 28311038 = true := by decide +kernel
theorem v56622078 : checked 25 56622078 = true := by decide +kernel
theorem v113244158 : checked 26 113244158 = true := by decide +kernel
theorem v226488318 : checked 27 226488318 = true := by decide +kernel
theorem v452976638 : checked 28 452976638 = true := by decide +kernel
theorem v905953278 : checked 29 905953278 = true := by decide +kernel
theorem v905953279 : checked 29 905953279 = true := by decide +kernel
theorem v452976639 : checked 28 452976639 = true := join 28 452976639 (by decide +kernel) v905953278 v905953279
theorem v226488319 : checked 27 226488319 = true := join 27 226488319 (by decide +kernel) v452976638 v452976639
theorem v113244159 : checked 26 113244159 = true := join 26 113244159 (by decide +kernel) v226488318 v226488319
theorem v56622079 : checked 25 56622079 = true := join 25 56622079 (by decide +kernel) v113244158 v113244159
theorem v28311039 : checked 24 28311039 = true := join 24 28311039 (by decide +kernel) v56622078 v56622079
theorem v14155519 : checked 23 14155519 = true := join 23 14155519 (by decide +kernel) v28311038 v28311039
theorem v7077759 : checked 22 7077759 = true := join 22 7077759 (by decide +kernel) v14155518 v14155519
theorem v3538879 : checked 21 3538879 = true := join 21 3538879 (by decide +kernel) v7077758 v7077759
theorem v1769439 : checked 20 1769439 = true := join 20 1769439 (by decide +kernel) v3538878 v3538879
theorem v884719 : checked 19 884719 = true := join 19 884719 (by decide +kernel) v1769438 v1769439
theorem v442359 : checked 18 442359 = true := join 18 442359 (by decide +kernel) v884718 v884719
theorem v221179 : checked 17 221179 = true := join 17 221179 (by decide +kernel) v442358 v442359
theorem v110589 : checked 16 110589 = true := join 16 110589 (by decide +kernel) v221178 v221179
theorem v55294 : checked 15 55294 = true := join 15 55294 (by decide +kernel) v110588 v110589
theorem v221180 : checked 17 221180 = true := by decide +kernel
theorem v442362 : checked 18 442362 = true := by decide +kernel
theorem v884726 : checked 19 884726 = true := by decide +kernel
theorem v1769454 : checked 20 1769454 = true := by decide +kernel
theorem v3538910 : checked 21 3538910 = true := by decide +kernel
theorem v7077822 : checked 22 7077822 = true := by decide +kernel
theorem v14155646 : checked 23 14155646 = true := by decide +kernel
theorem v28311294 : checked 24 28311294 = true := by decide +kernel
theorem v56622590 : checked 25 56622590 = true := by decide +kernel
theorem v56622591 : checked 25 56622591 = true := by decide +kernel
theorem v28311295 : checked 24 28311295 = true := join 24 28311295 (by decide +kernel) v56622590 v56622591
theorem v14155647 : checked 23 14155647 = true := join 23 14155647 (by decide +kernel) v28311294 v28311295
theorem v7077823 : checked 22 7077823 = true := join 22 7077823 (by decide +kernel) v14155646 v14155647
theorem v3538911 : checked 21 3538911 = true := join 21 3538911 (by decide +kernel) v7077822 v7077823
theorem v1769455 : checked 20 1769455 = true := join 20 1769455 (by decide +kernel) v3538910 v3538911
theorem v884727 : checked 19 884727 = true := join 19 884727 (by decide +kernel) v1769454 v1769455
theorem v442363 : checked 18 442363 = true := join 18 442363 (by decide +kernel) v884726 v884727
theorem v221181 : checked 17 221181 = true := join 17 221181 (by decide +kernel) v442362 v442363
theorem v110590 : checked 16 110590 = true := join 16 110590 (by decide +kernel) v221180 v221181
theorem v442364 : checked 18 442364 = true := by decide +kernel
theorem v884730 : checked 19 884730 = true := by decide +kernel
theorem v1769462 : checked 20 1769462 = true := by decide +kernel
theorem v3538926 : checked 21 3538926 = true := by decide +kernel
theorem v7077854 : checked 22 7077854 = true := by decide +kernel
theorem v14155710 : checked 23 14155710 = true := by decide +kernel
theorem v28311422 : checked 24 28311422 = true := by decide +kernel
theorem v56622846 : checked 25 56622846 = true := by decide +kernel
theorem v113245694 : checked 26 113245694 = true := by decide +kernel
theorem v226491390 : checked 27 226491390 = true := by decide +kernel
theorem v226491391 : checked 27 226491391 = true := by decide +kernel
theorem v113245695 : checked 26 113245695 = true := join 26 113245695 (by decide +kernel) v226491390 v226491391
theorem v56622847 : checked 25 56622847 = true := join 25 56622847 (by decide +kernel) v113245694 v113245695
theorem v28311423 : checked 24 28311423 = true := join 24 28311423 (by decide +kernel) v56622846 v56622847
theorem v14155711 : checked 23 14155711 = true := join 23 14155711 (by decide +kernel) v28311422 v28311423
theorem v7077855 : checked 22 7077855 = true := join 22 7077855 (by decide +kernel) v14155710 v14155711
theorem v3538927 : checked 21 3538927 = true := join 21 3538927 (by decide +kernel) v7077854 v7077855
theorem v1769463 : checked 20 1769463 = true := join 20 1769463 (by decide +kernel) v3538926 v3538927
theorem v884731 : checked 19 884731 = true := join 19 884731 (by decide +kernel) v1769462 v1769463
theorem v442365 : checked 18 442365 = true := join 18 442365 (by decide +kernel) v884730 v884731
theorem v221182 : checked 17 221182 = true := join 17 221182 (by decide +kernel) v442364 v442365
theorem v884732 : checked 19 884732 = true := by decide +kernel
theorem v884733 : checked 19 884733 = true := by decide +kernel
theorem v442366 : checked 18 442366 = true := join 18 442366 (by decide +kernel) v884732 v884733
theorem v1769468 : checked 20 1769468 = true := by decide +kernel
theorem v3538938 : checked 21 3538938 = true := by decide +kernel
theorem v7077878 : checked 22 7077878 = true := by decide +kernel
theorem v14155758 : checked 23 14155758 = true := by decide +kernel
theorem v28311518 : checked 24 28311518 = true := by decide +kernel
theorem v56623038 : checked 25 56623038 = true := by decide +kernel
theorem v113246078 : checked 26 113246078 = true := by decide +kernel
theorem v226492158 : checked 27 226492158 = true := by decide +kernel
theorem v452984318 : checked 28 452984318 = true := by decide +kernel
theorem v452984319 : checked 28 452984319 = true := by decide +kernel
theorem v226492159 : checked 27 226492159 = true := join 27 226492159 (by decide +kernel) v452984318 v452984319
theorem v113246079 : checked 26 113246079 = true := join 26 113246079 (by decide +kernel) v226492158 v226492159
theorem v56623039 : checked 25 56623039 = true := join 25 56623039 (by decide +kernel) v113246078 v113246079
theorem v28311519 : checked 24 28311519 = true := join 24 28311519 (by decide +kernel) v56623038 v56623039
theorem v14155759 : checked 23 14155759 = true := join 23 14155759 (by decide +kernel) v28311518 v28311519
theorem v7077879 : checked 22 7077879 = true := join 22 7077879 (by decide +kernel) v14155758 v14155759
theorem v3538939 : checked 21 3538939 = true := join 21 3538939 (by decide +kernel) v7077878 v7077879
theorem v1769469 : checked 20 1769469 = true := join 20 1769469 (by decide +kernel) v3538938 v3538939
theorem v884734 : checked 19 884734 = true := join 19 884734 (by decide +kernel) v1769468 v1769469
theorem v3538940 : checked 21 3538940 = true := by decide +kernel
theorem v7077882 : checked 22 7077882 = true := by decide +kernel
theorem v14155766 : checked 23 14155766 = true := by decide +kernel
theorem v28311534 : checked 24 28311534 = true := by decide +kernel
theorem v56623070 : checked 25 56623070 = true := by decide +kernel
theorem v56623071 : checked 25 56623071 = true := by decide +kernel
theorem v28311535 : checked 24 28311535 = true := join 24 28311535 (by decide +kernel) v56623070 v56623071
theorem v14155767 : checked 23 14155767 = true := join 23 14155767 (by decide +kernel) v28311534 v28311535
theorem v7077883 : checked 22 7077883 = true := join 22 7077883 (by decide +kernel) v14155766 v14155767
theorem v3538941 : checked 21 3538941 = true := join 21 3538941 (by decide +kernel) v7077882 v7077883
theorem v1769470 : checked 20 1769470 = true := join 20 1769470 (by decide +kernel) v3538940 v3538941
theorem v3538942 : checked 21 3538942 = true := by decide +kernel
theorem v14155772 : checked 23 14155772 = true := by decide +kernel
theorem v28311546 : checked 24 28311546 = true := by decide +kernel
theorem v56623094 : checked 25 56623094 = true := by decide +kernel
theorem v113246190 : checked 26 113246190 = true := by decide +kernel
theorem v226492382 : checked 27 226492382 = true := by decide +kernel
theorem v452984766 : checked 28 452984766 = true := by decide +kernel
theorem v452984767 : checked 28 452984767 = true := by decide +kernel
theorem v226492383 : checked 27 226492383 = true := join 27 226492383 (by decide +kernel) v452984766 v452984767
theorem v113246191 : checked 26 113246191 = true := join 26 113246191 (by decide +kernel) v226492382 v226492383
theorem v56623095 : checked 25 56623095 = true := join 25 56623095 (by decide +kernel) v113246190 v113246191
theorem v28311547 : checked 24 28311547 = true := join 24 28311547 (by decide +kernel) v56623094 v56623095
theorem v14155773 : checked 23 14155773 = true := join 23 14155773 (by decide +kernel) v28311546 v28311547
theorem v7077886 : checked 22 7077886 = true := join 22 7077886 (by decide +kernel) v14155772 v14155773
theorem v28311548 : checked 24 28311548 = true := by decide +kernel
theorem v28311549 : checked 24 28311549 = true := by decide +kernel
theorem v14155774 : checked 23 14155774 = true := join 23 14155774 (by decide +kernel) v28311548 v28311549
theorem v28311550 : checked 24 28311550 = true := by decide +kernel
theorem v56623102 : checked 25 56623102 = true := by decide +kernel
theorem v113246206 : checked 26 113246206 = true := by decide +kernel
theorem v226492414 : checked 27 226492414 = true := by decide +kernel
theorem v452984830 : checked 28 452984830 = true := by decide +kernel
theorem v905969662 : checked 29 905969662 = true := by decide +kernel
theorem v1811939326 : checked 30 1811939326 = true := by decide +kernel
theorem v3623878654 : checked 31 3623878654 = true := by decide +kernel
theorem v7247757310 : checked 32 7247757310 = true := by decide +kernel
theorem v14495514622 : checked 33 14495514622 = true := by decide +kernel
theorem v28991029246 : checked 34 28991029246 = true := by decide +kernel
theorem v57982058494 : checked 35 57982058494 = true := by decide +kernel
theorem v115964116990 : checked 36 115964116990 = true := by decide +kernel
theorem v231928233982 : checked 37 231928233982 = true := by decide +kernel
theorem v463856467966 : checked 38 463856467966 = true := by decide +kernel
theorem v927712935934 : checked 39 927712935934 = true := by decide +kernel
theorem v1855425871870 : checked 40 1855425871870 = true := by decide +kernel
theorem v3710851743742 : checked 41 3710851743742 = true := by decide +kernel
theorem v7421703487486 : checked 42 7421703487486 = true := by decide +kernel
theorem v14843406974974 : checked 43 14843406974974 = true := by decide +kernel
theorem v29686813949950 : checked 44 29686813949950 = true := by decide +kernel
theorem v59373627899902 : checked 45 59373627899902 = true := by decide +kernel
theorem v118747255799806 : checked 46 118747255799806 = true := by decide +kernel
theorem v237494511599614 : checked 47 237494511599614 = true := by decide +kernel
theorem v474989023199230 : checked 48 474989023199230 = true := by decide +kernel
theorem v474989023199231 : checked 48 474989023199231 = true := by decide +kernel
theorem v237494511599615 : checked 47 237494511599615 = true := join 47 237494511599615 (by decide +kernel) v474989023199230 v474989023199231
theorem v118747255799807 : checked 46 118747255799807 = true := join 46 118747255799807 (by decide +kernel) v237494511599614 v237494511599615
theorem v59373627899903 : checked 45 59373627899903 = true := join 45 59373627899903 (by decide +kernel) v118747255799806 v118747255799807
theorem v29686813949951 : checked 44 29686813949951 = true := join 44 29686813949951 (by decide +kernel) v59373627899902 v59373627899903
theorem v14843406974975 : checked 43 14843406974975 = true := join 43 14843406974975 (by decide +kernel) v29686813949950 v29686813949951
theorem v7421703487487 : checked 42 7421703487487 = true := join 42 7421703487487 (by decide +kernel) v14843406974974 v14843406974975
theorem v3710851743743 : checked 41 3710851743743 = true := join 41 3710851743743 (by decide +kernel) v7421703487486 v7421703487487
theorem v1855425871871 : checked 40 1855425871871 = true := join 40 1855425871871 (by decide +kernel) v3710851743742 v3710851743743
theorem v927712935935 : checked 39 927712935935 = true := join 39 927712935935 (by decide +kernel) v1855425871870 v1855425871871
theorem v463856467967 : checked 38 463856467967 = true := join 38 463856467967 (by decide +kernel) v927712935934 v927712935935
theorem v231928233983 : checked 37 231928233983 = true := join 37 231928233983 (by decide +kernel) v463856467966 v463856467967
theorem v115964116991 : checked 36 115964116991 = true := join 36 115964116991 (by decide +kernel) v231928233982 v231928233983
theorem v57982058495 : checked 35 57982058495 = true := join 35 57982058495 (by decide +kernel) v115964116990 v115964116991
theorem v28991029247 : checked 34 28991029247 = true := join 34 28991029247 (by decide +kernel) v57982058494 v57982058495
theorem v14495514623 : checked 33 14495514623 = true := join 33 14495514623 (by decide +kernel) v28991029246 v28991029247
theorem v7247757311 : checked 32 7247757311 = true := join 32 7247757311 (by decide +kernel) v14495514622 v14495514623
theorem v3623878655 : checked 31 3623878655 = true := join 31 3623878655 (by decide +kernel) v7247757310 v7247757311
theorem v1811939327 : checked 30 1811939327 = true := join 30 1811939327 (by decide +kernel) v3623878654 v3623878655
theorem v905969663 : checked 29 905969663 = true := join 29 905969663 (by decide +kernel) v1811939326 v1811939327
theorem v452984831 : checked 28 452984831 = true := join 28 452984831 (by decide +kernel) v905969662 v905969663
theorem v226492415 : checked 27 226492415 = true := join 27 226492415 (by decide +kernel) v452984830 v452984831
theorem v113246207 : checked 26 113246207 = true := join 26 113246207 (by decide +kernel) v226492414 v226492415
theorem v56623103 : checked 25 56623103 = true := join 25 56623103 (by decide +kernel) v113246206 v113246207
theorem v28311551 : checked 24 28311551 = true := join 24 28311551 (by decide +kernel) v56623102 v56623103
theorem v14155775 : checked 23 14155775 = true := join 23 14155775 (by decide +kernel) v28311550 v28311551
theorem v7077887 : checked 22 7077887 = true := join 22 7077887 (by decide +kernel) v14155774 v14155775
theorem v3538943 : checked 21 3538943 = true := join 21 3538943 (by decide +kernel) v7077886 v7077887
theorem v1769471 : checked 20 1769471 = true := join 20 1769471 (by decide +kernel) v3538942 v3538943
theorem v884735 : checked 19 884735 = true := join 19 884735 (by decide +kernel) v1769470 v1769471
theorem v442367 : checked 18 442367 = true := join 18 442367 (by decide +kernel) v884734 v884735
theorem v221183 : checked 17 221183 = true := join 17 221183 (by decide +kernel) v442366 v442367
theorem v110591 : checked 16 110591 = true := join 16 110591 (by decide +kernel) v221182 v221183
theorem v55295 : checked 15 55295 = true := join 15 55295 (by decide +kernel) v110590 v110591
theorem v27647 : checked 14 27647 = true := join 14 27647 (by decide +kernel) v55294 v55295
theorem v13823 : checked 13 13823 = true := join 13 13823 (by decide +kernel) v27646 v27647
theorem v6911 : checked 12 6911 = true := join 12 6911 (by decide +kernel) v13822 v13823
theorem v3455 : checked 11 3455 = true := join 11 3455 (by decide +kernel) v6910 v6911
theorem v216 : checked 7 216 = true := by decide +kernel
theorem v434 : checked 8 434 = true := by decide +kernel
theorem v870 : checked 9 870 = true := by decide +kernel
theorem v1742 : checked 10 1742 = true := by decide +kernel
theorem v3486 : checked 11 3486 = true := by decide +kernel
theorem v6974 : checked 12 6974 = true := by decide +kernel
theorem v13950 : checked 13 13950 = true := by decide +kernel
theorem v27902 : checked 14 27902 = true := by decide +kernel
theorem v55806 : checked 15 55806 = true := by decide +kernel
theorem v111614 : checked 16 111614 = true := by decide +kernel
theorem v223230 : checked 17 223230 = true := by decide +kernel
theorem v446462 : checked 18 446462 = true := by decide +kernel
theorem v892926 : checked 19 892926 = true := by decide +kernel
theorem v1785854 : checked 20 1785854 = true := by decide +kernel
theorem v3571710 : checked 21 3571710 = true := by decide +kernel
theorem v7143422 : checked 22 7143422 = true := by decide +kernel
theorem v14286846 : checked 23 14286846 = true := by decide +kernel
theorem v28573694 : checked 24 28573694 = true := by decide +kernel
theorem v57147390 : checked 25 57147390 = true := by decide +kernel
theorem v114294782 : checked 26 114294782 = true := by decide +kernel
theorem v114294783 : checked 26 114294783 = true := by decide +kernel
theorem v57147391 : checked 25 57147391 = true := join 25 57147391 (by decide +kernel) v114294782 v114294783
theorem v28573695 : checked 24 28573695 = true := join 24 28573695 (by decide +kernel) v57147390 v57147391
theorem v14286847 : checked 23 14286847 = true := join 23 14286847 (by decide +kernel) v28573694 v28573695
theorem v7143423 : checked 22 7143423 = true := join 22 7143423 (by decide +kernel) v14286846 v14286847
theorem v3571711 : checked 21 3571711 = true := join 21 3571711 (by decide +kernel) v7143422 v7143423
theorem v1785855 : checked 20 1785855 = true := join 20 1785855 (by decide +kernel) v3571710 v3571711
theorem v892927 : checked 19 892927 = true := join 19 892927 (by decide +kernel) v1785854 v1785855
theorem v446463 : checked 18 446463 = true := join 18 446463 (by decide +kernel) v892926 v892927
theorem v223231 : checked 17 223231 = true := join 17 223231 (by decide +kernel) v446462 v446463
theorem v111615 : checked 16 111615 = true := join 16 111615 (by decide +kernel) v223230 v223231
theorem v55807 : checked 15 55807 = true := join 15 55807 (by decide +kernel) v111614 v111615
theorem v27903 : checked 14 27903 = true := join 14 27903 (by decide +kernel) v55806 v55807
theorem v13951 : checked 13 13951 = true := join 13 13951 (by decide +kernel) v27902 v27903
theorem v6975 : checked 12 6975 = true := join 12 6975 (by decide +kernel) v13950 v13951
theorem v3487 : checked 11 3487 = true := join 11 3487 (by decide +kernel) v6974 v6975
theorem v1743 : checked 10 1743 = true := join 10 1743 (by decide +kernel) v3486 v3487
theorem v871 : checked 9 871 = true := join 9 871 (by decide +kernel) v1742 v1743
theorem v435 : checked 8 435 = true := join 8 435 (by decide +kernel) v870 v871
theorem v217 : checked 7 217 = true := join 7 217 (by decide +kernel) v434 v435
theorem v108 : checked 6 108 = true := join 6 108 (by decide +kernel) v216 v217
theorem v436 : checked 8 436 = true := by decide +kernel
theorem v874 : checked 9 874 = true := by decide +kernel
theorem v1750 : checked 10 1750 = true := by decide +kernel
theorem v3502 : checked 11 3502 = true := by decide +kernel
theorem v7006 : checked 12 7006 = true := by decide +kernel
theorem v14014 : checked 13 14014 = true := by decide +kernel
theorem v28030 : checked 14 28030 = true := by decide +kernel
theorem v56062 : checked 15 56062 = true := by decide +kernel
theorem v112126 : checked 16 112126 = true := by decide +kernel
theorem v224254 : checked 17 224254 = true := by decide +kernel
theorem v448510 : checked 18 448510 = true := by decide +kernel
theorem v897022 : checked 19 897022 = true := by decide +kernel
theorem v1794046 : checked 20 1794046 = true := by decide +kernel
theorem v3588094 : checked 21 3588094 = true := by decide +kernel
theorem v7176190 : checked 22 7176190 = true := by decide +kernel
theorem v14352382 : checked 23 14352382 = true := by decide +kernel
theorem v28704766 : checked 24 28704766 = true := by decide +kernel
theorem v57409534 : checked 25 57409534 = true := by decide +kernel
theorem v114819070 : checked 26 114819070 = true := by decide +kernel
theorem v114819071 : checked 26 114819071 = true := by decide +kernel
theorem v57409535 : checked 25 57409535 = true := join 25 57409535 (by decide +kernel) v114819070 v114819071
theorem v28704767 : checked 24 28704767 = true := join 24 28704767 (by decide +kernel) v57409534 v57409535
theorem v14352383 : checked 23 14352383 = true := join 23 14352383 (by decide +kernel) v28704766 v28704767
theorem v7176191 : checked 22 7176191 = true := join 22 7176191 (by decide +kernel) v14352382 v14352383
theorem v3588095 : checked 21 3588095 = true := join 21 3588095 (by decide +kernel) v7176190 v7176191
theorem v1794047 : checked 20 1794047 = true := join 20 1794047 (by decide +kernel) v3588094 v3588095
theorem v897023 : checked 19 897023 = true := join 19 897023 (by decide +kernel) v1794046 v1794047
theorem v448511 : checked 18 448511 = true := join 18 448511 (by decide +kernel) v897022 v897023
theorem v224255 : checked 17 224255 = true := join 17 224255 (by decide +kernel) v448510 v448511
theorem v112127 : checked 16 112127 = true := join 16 112127 (by decide +kernel) v224254 v224255
theorem v56063 : checked 15 56063 = true := join 15 56063 (by decide +kernel) v112126 v112127
theorem v28031 : checked 14 28031 = true := join 14 28031 (by decide +kernel) v56062 v56063
theorem v14015 : checked 13 14015 = true := join 13 14015 (by decide +kernel) v28030 v28031
theorem v7007 : checked 12 7007 = true := join 12 7007 (by decide +kernel) v14014 v14015
theorem v3503 : checked 11 3503 = true := join 11 3503 (by decide +kernel) v7006 v7007
theorem v1751 : checked 10 1751 = true := join 10 1751 (by decide +kernel) v3502 v3503
theorem v875 : checked 9 875 = true := join 9 875 (by decide +kernel) v1750 v1751
theorem v437 : checked 8 437 = true := join 8 437 (by decide +kernel) v874 v875
theorem v218 : checked 7 218 = true := join 7 218 (by decide +kernel) v436 v437

end Erdos789

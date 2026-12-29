import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v49144 : checked 15 49144 = true := by decide +kernel
theorem v98290 : checked 16 98290 = true := by decide +kernel
theorem v196582 : checked 17 196582 = true := by decide +kernel
theorem v393166 : checked 18 393166 = true := by decide +kernel
theorem v786334 : checked 19 786334 = true := by decide +kernel
theorem v1572670 : checked 20 1572670 = true := by decide +kernel
theorem v3145342 : checked 21 3145342 = true := by decide +kernel
theorem v6290686 : checked 22 6290686 = true := by decide +kernel
theorem v12581374 : checked 23 12581374 = true := by decide +kernel
theorem v25162750 : checked 24 25162750 = true := by decide +kernel
theorem v50325502 : checked 25 50325502 = true := by decide +kernel
theorem v100651006 : checked 26 100651006 = true := by decide +kernel
theorem v201302014 : checked 27 201302014 = true := by decide +kernel
theorem v402604030 : checked 28 402604030 = true := by decide +kernel
theorem v402604031 : checked 28 402604031 = true := by decide +kernel
theorem v201302015 : checked 27 201302015 = true := join 27 201302015 (by decide +kernel) v402604030 v402604031
theorem v100651007 : checked 26 100651007 = true := join 26 100651007 (by decide +kernel) v201302014 v201302015
theorem v50325503 : checked 25 50325503 = true := join 25 50325503 (by decide +kernel) v100651006 v100651007
theorem v25162751 : checked 24 25162751 = true := join 24 25162751 (by decide +kernel) v50325502 v50325503
theorem v12581375 : checked 23 12581375 = true := join 23 12581375 (by decide +kernel) v25162750 v25162751
theorem v6290687 : checked 22 6290687 = true := join 22 6290687 (by decide +kernel) v12581374 v12581375
theorem v3145343 : checked 21 3145343 = true := join 21 3145343 (by decide +kernel) v6290686 v6290687
theorem v1572671 : checked 20 1572671 = true := join 20 1572671 (by decide +kernel) v3145342 v3145343
theorem v786335 : checked 19 786335 = true := join 19 786335 (by decide +kernel) v1572670 v1572671
theorem v393167 : checked 18 393167 = true := join 18 393167 (by decide +kernel) v786334 v786335
theorem v196583 : checked 17 196583 = true := join 17 196583 (by decide +kernel) v393166 v393167
theorem v98291 : checked 16 98291 = true := join 16 98291 (by decide +kernel) v196582 v196583
theorem v49145 : checked 15 49145 = true := join 15 49145 (by decide +kernel) v98290 v98291
theorem v24572 : checked 14 24572 = true := join 14 24572 (by decide +kernel) v49144 v49145
theorem v98292 : checked 16 98292 = true := by decide +kernel
theorem v196586 : checked 17 196586 = true := by decide +kernel
theorem v393174 : checked 18 393174 = true := by decide +kernel
theorem v786350 : checked 19 786350 = true := by decide +kernel
theorem v1572702 : checked 20 1572702 = true := by decide +kernel
theorem v3145406 : checked 21 3145406 = true := by decide +kernel
theorem v6290814 : checked 22 6290814 = true := by decide +kernel
theorem v12581630 : checked 23 12581630 = true := by decide +kernel
theorem v25163262 : checked 24 25163262 = true := by decide +kernel
theorem v50326526 : checked 25 50326526 = true := by decide +kernel
theorem v50326527 : checked 25 50326527 = true := by decide +kernel
theorem v25163263 : checked 24 25163263 = true := join 24 25163263 (by decide +kernel) v50326526 v50326527
theorem v12581631 : checked 23 12581631 = true := join 23 12581631 (by decide +kernel) v25163262 v25163263
theorem v6290815 : checked 22 6290815 = true := join 22 6290815 (by decide +kernel) v12581630 v12581631
theorem v3145407 : checked 21 3145407 = true := join 21 3145407 (by decide +kernel) v6290814 v6290815
theorem v1572703 : checked 20 1572703 = true := join 20 1572703 (by decide +kernel) v3145406 v3145407
theorem v786351 : checked 19 786351 = true := join 19 786351 (by decide +kernel) v1572702 v1572703
theorem v393175 : checked 18 393175 = true := join 18 393175 (by decide +kernel) v786350 v786351
theorem v196587 : checked 17 196587 = true := join 17 196587 (by decide +kernel) v393174 v393175
theorem v98293 : checked 16 98293 = true := join 16 98293 (by decide +kernel) v196586 v196587
theorem v49146 : checked 15 49146 = true := join 15 49146 (by decide +kernel) v98292 v98293
theorem v196588 : checked 17 196588 = true := by decide +kernel
theorem v393178 : checked 18 393178 = true := by decide +kernel
theorem v786358 : checked 19 786358 = true := by decide +kernel
theorem v1572718 : checked 20 1572718 = true := by decide +kernel
theorem v3145438 : checked 21 3145438 = true := by decide +kernel
theorem v6290878 : checked 22 6290878 = true := by decide +kernel
theorem v12581758 : checked 23 12581758 = true := by decide +kernel
theorem v25163518 : checked 24 25163518 = true := by decide +kernel
theorem v25163519 : checked 24 25163519 = true := by decide +kernel
theorem v12581759 : checked 23 12581759 = true := join 23 12581759 (by decide +kernel) v25163518 v25163519
theorem v6290879 : checked 22 6290879 = true := join 22 6290879 (by decide +kernel) v12581758 v12581759
theorem v3145439 : checked 21 3145439 = true := join 21 3145439 (by decide +kernel) v6290878 v6290879
theorem v1572719 : checked 20 1572719 = true := join 20 1572719 (by decide +kernel) v3145438 v3145439
theorem v786359 : checked 19 786359 = true := join 19 786359 (by decide +kernel) v1572718 v1572719
theorem v393179 : checked 18 393179 = true := join 18 393179 (by decide +kernel) v786358 v786359
theorem v196589 : checked 17 196589 = true := join 17 196589 (by decide +kernel) v393178 v393179
theorem v98294 : checked 16 98294 = true := join 16 98294 (by decide +kernel) v196588 v196589
theorem v393180 : checked 18 393180 = true := by decide +kernel
theorem v786362 : checked 19 786362 = true := by decide +kernel
theorem v1572726 : checked 20 1572726 = true := by decide +kernel
theorem v3145454 : checked 21 3145454 = true := by decide +kernel
theorem v6290910 : checked 22 6290910 = true := by decide +kernel
theorem v12581822 : checked 23 12581822 = true := by decide +kernel
theorem v25163646 : checked 24 25163646 = true := by decide +kernel
theorem v50327294 : checked 25 50327294 = true := by decide +kernel
theorem v100654590 : checked 26 100654590 = true := by decide +kernel
theorem v201309182 : checked 27 201309182 = true := by decide +kernel
theorem v201309183 : checked 27 201309183 = true := by decide +kernel
theorem v100654591 : checked 26 100654591 = true := join 26 100654591 (by decide +kernel) v201309182 v201309183
theorem v50327295 : checked 25 50327295 = true := join 25 50327295 (by decide +kernel) v100654590 v100654591
theorem v25163647 : checked 24 25163647 = true := join 24 25163647 (by decide +kernel) v50327294 v50327295
theorem v12581823 : checked 23 12581823 = true := join 23 12581823 (by decide +kernel) v25163646 v25163647
theorem v6290911 : checked 22 6290911 = true := join 22 6290911 (by decide +kernel) v12581822 v12581823
theorem v3145455 : checked 21 3145455 = true := join 21 3145455 (by decide +kernel) v6290910 v6290911
theorem v1572727 : checked 20 1572727 = true := join 20 1572727 (by decide +kernel) v3145454 v3145455
theorem v786363 : checked 19 786363 = true := join 19 786363 (by decide +kernel) v1572726 v1572727
theorem v393181 : checked 18 393181 = true := join 18 393181 (by decide +kernel) v786362 v786363
theorem v196590 : checked 17 196590 = true := join 17 196590 (by decide +kernel) v393180 v393181
theorem v786364 : checked 19 786364 = true := by decide +kernel
theorem v1572730 : checked 20 1572730 = true := by decide +kernel
theorem v3145462 : checked 21 3145462 = true := by decide +kernel
theorem v6290926 : checked 22 6290926 = true := by decide +kernel
theorem v12581854 : checked 23 12581854 = true := by decide +kernel
theorem v25163710 : checked 24 25163710 = true := by decide +kernel
theorem v50327422 : checked 25 50327422 = true := by decide +kernel
theorem v50327423 : checked 25 50327423 = true := by decide +kernel
theorem v25163711 : checked 24 25163711 = true := join 24 25163711 (by decide +kernel) v50327422 v50327423
theorem v12581855 : checked 23 12581855 = true := join 23 12581855 (by decide +kernel) v25163710 v25163711
theorem v6290927 : checked 22 6290927 = true := join 22 6290927 (by decide +kernel) v12581854 v12581855
theorem v3145463 : checked 21 3145463 = true := join 21 3145463 (by decide +kernel) v6290926 v6290927
theorem v1572731 : checked 20 1572731 = true := join 20 1572731 (by decide +kernel) v3145462 v3145463
theorem v786365 : checked 19 786365 = true := join 19 786365 (by decide +kernel) v1572730 v1572731
theorem v393182 : checked 18 393182 = true := join 18 393182 (by decide +kernel) v786364 v786365
theorem v1572732 : checked 20 1572732 = true := by decide +kernel
theorem v3145466 : checked 21 3145466 = true := by decide +kernel
theorem v6290934 : checked 22 6290934 = true := by decide +kernel
theorem v12581870 : checked 23 12581870 = true := by decide +kernel
theorem v25163742 : checked 24 25163742 = true := by decide +kernel
theorem v50327486 : checked 25 50327486 = true := by decide +kernel
theorem v100654974 : checked 26 100654974 = true := by decide +kernel
theorem v201309950 : checked 27 201309950 = true := by decide +kernel
theorem v402619902 : checked 28 402619902 = true := by decide +kernel
theorem v402619903 : checked 28 402619903 = true := by decide +kernel
theorem v201309951 : checked 27 201309951 = true := join 27 201309951 (by decide +kernel) v402619902 v402619903
theorem v100654975 : checked 26 100654975 = true := join 26 100654975 (by decide +kernel) v201309950 v201309951
theorem v50327487 : checked 25 50327487 = true := join 25 50327487 (by decide +kernel) v100654974 v100654975
theorem v25163743 : checked 24 25163743 = true := join 24 25163743 (by decide +kernel) v50327486 v50327487
theorem v12581871 : checked 23 12581871 = true := join 23 12581871 (by decide +kernel) v25163742 v25163743
theorem v6290935 : checked 22 6290935 = true := join 22 6290935 (by decide +kernel) v12581870 v12581871
theorem v3145467 : checked 21 3145467 = true := join 21 3145467 (by decide +kernel) v6290934 v6290935
theorem v1572733 : checked 20 1572733 = true := join 20 1572733 (by decide +kernel) v3145466 v3145467
theorem v786366 : checked 19 786366 = true := join 19 786366 (by decide +kernel) v1572732 v1572733
theorem v3145468 : checked 21 3145468 = true := by decide +kernel
theorem v6290938 : checked 22 6290938 = true := by decide +kernel
theorem v12581878 : checked 23 12581878 = true := by decide +kernel
theorem v25163758 : checked 24 25163758 = true := by decide +kernel
theorem v50327518 : checked 25 50327518 = true := by decide +kernel
theorem v50327519 : checked 25 50327519 = true := by decide +kernel
theorem v25163759 : checked 24 25163759 = true := join 24 25163759 (by decide +kernel) v50327518 v50327519
theorem v12581879 : checked 23 12581879 = true := join 23 12581879 (by decide +kernel) v25163758 v25163759
theorem v6290939 : checked 22 6290939 = true := join 22 6290939 (by decide +kernel) v12581878 v12581879
theorem v3145469 : checked 21 3145469 = true := join 21 3145469 (by decide +kernel) v6290938 v6290939
theorem v1572734 : checked 20 1572734 = true := join 20 1572734 (by decide +kernel) v3145468 v3145469
theorem v6290940 : checked 22 6290940 = true := by decide +kernel
theorem v12581882 : checked 23 12581882 = true := by decide +kernel
theorem v25163766 : checked 24 25163766 = true := by decide +kernel
theorem v50327534 : checked 25 50327534 = true := by decide +kernel
theorem v100655070 : checked 26 100655070 = true := by decide +kernel
theorem v201310142 : checked 27 201310142 = true := by decide +kernel
theorem v402620286 : checked 28 402620286 = true := by decide +kernel
theorem v402620287 : checked 28 402620287 = true := by decide +kernel
theorem v201310143 : checked 27 201310143 = true := join 27 201310143 (by decide +kernel) v402620286 v402620287
theorem v100655071 : checked 26 100655071 = true := join 26 100655071 (by decide +kernel) v201310142 v201310143
theorem v50327535 : checked 25 50327535 = true := join 25 50327535 (by decide +kernel) v100655070 v100655071
theorem v25163767 : checked 24 25163767 = true := join 24 25163767 (by decide +kernel) v50327534 v50327535
theorem v12581883 : checked 23 12581883 = true := join 23 12581883 (by decide +kernel) v25163766 v25163767
theorem v6290941 : checked 22 6290941 = true := join 22 6290941 (by decide +kernel) v12581882 v12581883
theorem v3145470 : checked 21 3145470 = true := join 21 3145470 (by decide +kernel) v6290940 v6290941
theorem v12581884 : checked 23 12581884 = true := by decide +kernel
theorem v25163770 : checked 24 25163770 = true := by decide +kernel
theorem v50327542 : checked 25 50327542 = true := by decide +kernel
theorem v100655086 : checked 26 100655086 = true := by decide +kernel
theorem v201310174 : checked 27 201310174 = true := by decide +kernel
theorem v201310175 : checked 27 201310175 = true := by decide +kernel
theorem v100655087 : checked 26 100655087 = true := join 26 100655087 (by decide +kernel) v201310174 v201310175
theorem v50327543 : checked 25 50327543 = true := join 25 50327543 (by decide +kernel) v100655086 v100655087
theorem v25163771 : checked 24 25163771 = true := join 24 25163771 (by decide +kernel) v50327542 v50327543
theorem v12581885 : checked 23 12581885 = true := join 23 12581885 (by decide +kernel) v25163770 v25163771
theorem v6290942 : checked 22 6290942 = true := join 22 6290942 (by decide +kernel) v12581884 v12581885
theorem v25163772 : checked 24 25163772 = true := by decide +kernel
theorem v50327546 : checked 25 50327546 = true := by decide +kernel
theorem v100655094 : checked 26 100655094 = true := by decide +kernel
theorem v201310190 : checked 27 201310190 = true := by decide +kernel
theorem v402620382 : checked 28 402620382 = true := by decide +kernel
theorem v402620383 : checked 28 402620383 = true := by decide +kernel
theorem v201310191 : checked 27 201310191 = true := join 27 201310191 (by decide +kernel) v402620382 v402620383
theorem v100655095 : checked 26 100655095 = true := join 26 100655095 (by decide +kernel) v201310190 v201310191
theorem v50327547 : checked 25 50327547 = true := join 25 50327547 (by decide +kernel) v100655094 v100655095
theorem v25163773 : checked 24 25163773 = true := join 24 25163773 (by decide +kernel) v50327546 v50327547
theorem v12581886 : checked 23 12581886 = true := join 23 12581886 (by decide +kernel) v25163772 v25163773
theorem v50327548 : checked 25 50327548 = true := by decide +kernel
theorem v100655098 : checked 26 100655098 = true := by decide +kernel
theorem v201310198 : checked 27 201310198 = true := by decide +kernel
theorem v402620398 : checked 28 402620398 = true := by decide +kernel
theorem v805240798 : checked 29 805240798 = true := by decide +kernel
theorem v1610481598 : checked 30 1610481598 = true := by decide +kernel
theorem v3220963198 : checked 31 3220963198 = true := by decide +kernel
theorem v3220963199 : checked 31 3220963199 = true := by decide +kernel
theorem v1610481599 : checked 30 1610481599 = true := join 30 1610481599 (by decide +kernel) v3220963198 v3220963199
theorem v805240799 : checked 29 805240799 = true := join 29 805240799 (by decide +kernel) v1610481598 v1610481599
theorem v402620399 : checked 28 402620399 = true := join 28 402620399 (by decide +kernel) v805240798 v805240799
theorem v201310199 : checked 27 201310199 = true := join 27 201310199 (by decide +kernel) v402620398 v402620399
theorem v100655099 : checked 26 100655099 = true := join 26 100655099 (by decide +kernel) v201310198 v201310199
theorem v50327549 : checked 25 50327549 = true := join 25 50327549 (by decide +kernel) v100655098 v100655099
theorem v25163774 : checked 24 25163774 = true := join 24 25163774 (by decide +kernel) v50327548 v50327549
theorem v100655100 : checked 26 100655100 = true := by decide +kernel
theorem v201310202 : checked 27 201310202 = true := by decide +kernel
theorem v402620406 : checked 28 402620406 = true := by decide +kernel
theorem v805240814 : checked 29 805240814 = true := by decide +kernel
theorem v805240815 : checked 29 805240815 = true := by decide +kernel
theorem v402620407 : checked 28 402620407 = true := join 28 402620407 (by decide +kernel) v805240814 v805240815
theorem v201310203 : checked 27 201310203 = true := join 27 201310203 (by decide +kernel) v402620406 v402620407
theorem v100655101 : checked 26 100655101 = true := join 26 100655101 (by decide +kernel) v201310202 v201310203
theorem v50327550 : checked 25 50327550 = true := join 25 50327550 (by decide +kernel) v100655100 v100655101
theorem v201310204 : checked 27 201310204 = true := by decide +kernel
theorem v201310205 : checked 27 201310205 = true := by decide +kernel
theorem v100655102 : checked 26 100655102 = true := join 26 100655102 (by decide +kernel) v201310204 v201310205
theorem v402620412 : checked 28 402620412 = true := by decide +kernel
theorem v402620413 : checked 28 402620413 = true := by decide +kernel
theorem v201310206 : checked 27 201310206 = true := join 27 201310206 (by decide +kernel) v402620412 v402620413
theorem v402620414 : checked 28 402620414 = true := by decide +kernel
theorem v805240830 : checked 29 805240830 = true := by decide +kernel
theorem v1610481662 : checked 30 1610481662 = true := by decide +kernel
theorem v3220963326 : checked 31 3220963326 = true := by decide +kernel
theorem v6441926654 : checked 32 6441926654 = true := by decide +kernel
theorem v12883853310 : checked 33 12883853310 = true := by decide +kernel
theorem v25767706622 : checked 34 25767706622 = true := by decide +kernel
theorem v51535413246 : checked 35 51535413246 = true := by decide +kernel
theorem v103070826494 : checked 36 103070826494 = true := by decide +kernel
theorem v206141652990 : checked 37 206141652990 = true := by decide +kernel
theorem v412283305982 : checked 38 412283305982 = true := by decide +kernel
theorem v824566611966 : checked 39 824566611966 = true := by decide +kernel
theorem v1649133223934 : checked 40 1649133223934 = true := by decide +kernel
theorem v3298266447870 : checked 41 3298266447870 = true := by decide +kernel
theorem v6596532895742 : checked 42 6596532895742 = true := by decide +kernel
theorem v13193065791486 : checked 43 13193065791486 = true := by decide +kernel
theorem v26386131582974 : checked 44 26386131582974 = true := by decide +kernel
theorem v52772263165950 : checked 45 52772263165950 = true := by decide +kernel
theorem v105544526331902 : checked 46 105544526331902 = true := by decide +kernel
theorem v211089052663806 : checked 47 211089052663806 = true := by decide +kernel
theorem v211089052663807 : checked 47 211089052663807 = true := by decide +kernel
theorem v105544526331903 : checked 46 105544526331903 = true := join 46 105544526331903 (by decide +kernel) v211089052663806 v211089052663807
theorem v52772263165951 : checked 45 52772263165951 = true := join 45 52772263165951 (by decide +kernel) v105544526331902 v105544526331903
theorem v26386131582975 : checked 44 26386131582975 = true := join 44 26386131582975 (by decide +kernel) v52772263165950 v52772263165951
theorem v13193065791487 : checked 43 13193065791487 = true := join 43 13193065791487 (by decide +kernel) v26386131582974 v26386131582975
theorem v6596532895743 : checked 42 6596532895743 = true := join 42 6596532895743 (by decide +kernel) v13193065791486 v13193065791487
theorem v3298266447871 : checked 41 3298266447871 = true := join 41 3298266447871 (by decide +kernel) v6596532895742 v6596532895743
theorem v1649133223935 : checked 40 1649133223935 = true := join 40 1649133223935 (by decide +kernel) v3298266447870 v3298266447871
theorem v824566611967 : checked 39 824566611967 = true := join 39 824566611967 (by decide +kernel) v1649133223934 v1649133223935
theorem v412283305983 : checked 38 412283305983 = true := join 38 412283305983 (by decide +kernel) v824566611966 v824566611967
theorem v206141652991 : checked 37 206141652991 = true := join 37 206141652991 (by decide +kernel) v412283305982 v412283305983
theorem v103070826495 : checked 36 103070826495 = true := join 36 103070826495 (by decide +kernel) v206141652990 v206141652991
theorem v51535413247 : checked 35 51535413247 = true := join 35 51535413247 (by decide +kernel) v103070826494 v103070826495
theorem v25767706623 : checked 34 25767706623 = true := join 34 25767706623 (by decide +kernel) v51535413246 v51535413247
theorem v12883853311 : checked 33 12883853311 = true := join 33 12883853311 (by decide +kernel) v25767706622 v25767706623
theorem v6441926655 : checked 32 6441926655 = true := join 32 6441926655 (by decide +kernel) v12883853310 v12883853311
theorem v3220963327 : checked 31 3220963327 = true := join 31 3220963327 (by decide +kernel) v6441926654 v6441926655
theorem v1610481663 : checked 30 1610481663 = true := join 30 1610481663 (by decide +kernel) v3220963326 v3220963327
theorem v805240831 : checked 29 805240831 = true := join 29 805240831 (by decide +kernel) v1610481662 v1610481663
theorem v402620415 : checked 28 402620415 = true := join 28 402620415 (by decide +kernel) v805240830 v805240831
theorem v201310207 : checked 27 201310207 = true := join 27 201310207 (by decide +kernel) v402620414 v402620415
theorem v100655103 : checked 26 100655103 = true := join 26 100655103 (by decide +kernel) v201310206 v201310207
theorem v50327551 : checked 25 50327551 = true := join 25 50327551 (by decide +kernel) v100655102 v100655103
theorem v25163775 : checked 24 25163775 = true := join 24 25163775 (by decide +kernel) v50327550 v50327551
theorem v12581887 : checked 23 12581887 = true := join 23 12581887 (by decide +kernel) v25163774 v25163775
theorem v6290943 : checked 22 6290943 = true := join 22 6290943 (by decide +kernel) v12581886 v12581887
theorem v3145471 : checked 21 3145471 = true := join 21 3145471 (by decide +kernel) v6290942 v6290943
theorem v1572735 : checked 20 1572735 = true := join 20 1572735 (by decide +kernel) v3145470 v3145471
theorem v786367 : checked 19 786367 = true := join 19 786367 (by decide +kernel) v1572734 v1572735
theorem v393183 : checked 18 393183 = true := join 18 393183 (by decide +kernel) v786366 v786367
theorem v196591 : checked 17 196591 = true := join 17 196591 (by decide +kernel) v393182 v393183
theorem v98295 : checked 16 98295 = true := join 16 98295 (by decide +kernel) v196590 v196591
theorem v49147 : checked 15 49147 = true := join 15 49147 (by decide +kernel) v98294 v98295
theorem v24573 : checked 14 24573 = true := join 14 24573 (by decide +kernel) v49146 v49147
theorem v12286 : checked 13 12286 = true := join 13 12286 (by decide +kernel) v24572 v24573

end Erdos789

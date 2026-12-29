import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v15612 : checked 13 15612 = true := by decide +kernel
theorem v31226 : checked 14 31226 = true := by decide +kernel
theorem v62454 : checked 15 62454 = true := by decide +kernel
theorem v124910 : checked 16 124910 = true := by decide +kernel
theorem v249822 : checked 17 249822 = true := by decide +kernel
theorem v499646 : checked 18 499646 = true := by decide +kernel
theorem v999294 : checked 19 999294 = true := by decide +kernel
theorem v1998590 : checked 20 1998590 = true := by decide +kernel
theorem v3997182 : checked 21 3997182 = true := by decide +kernel
theorem v7994366 : checked 22 7994366 = true := by decide +kernel
theorem v7994367 : checked 22 7994367 = true := by decide +kernel
theorem v3997183 : checked 21 3997183 = true := join 21 3997183 (by decide +kernel) v7994366 v7994367
theorem v1998591 : checked 20 1998591 = true := join 20 1998591 (by decide +kernel) v3997182 v3997183
theorem v999295 : checked 19 999295 = true := join 19 999295 (by decide +kernel) v1998590 v1998591
theorem v499647 : checked 18 499647 = true := join 18 499647 (by decide +kernel) v999294 v999295
theorem v249823 : checked 17 249823 = true := join 17 249823 (by decide +kernel) v499646 v499647
theorem v124911 : checked 16 124911 = true := join 16 124911 (by decide +kernel) v249822 v249823
theorem v62455 : checked 15 62455 = true := join 15 62455 (by decide +kernel) v124910 v124911
theorem v31227 : checked 14 31227 = true := join 14 31227 (by decide +kernel) v62454 v62455
theorem v15613 : checked 13 15613 = true := join 13 15613 (by decide +kernel) v31226 v31227
theorem v7806 : checked 12 7806 = true := join 12 7806 (by decide +kernel) v15612 v15613
theorem v31228 : checked 14 31228 = true := by decide +kernel
theorem v62458 : checked 15 62458 = true := by decide +kernel
theorem v124918 : checked 16 124918 = true := by decide +kernel
theorem v249838 : checked 17 249838 = true := by decide +kernel
theorem v499678 : checked 18 499678 = true := by decide +kernel
theorem v999358 : checked 19 999358 = true := by decide +kernel
theorem v1998718 : checked 20 1998718 = true := by decide +kernel
theorem v3997438 : checked 21 3997438 = true := by decide +kernel
theorem v7994878 : checked 22 7994878 = true := by decide +kernel
theorem v15989758 : checked 23 15989758 = true := by decide +kernel
theorem v31979518 : checked 24 31979518 = true := by decide +kernel
theorem v63959038 : checked 25 63959038 = true := by decide +kernel
theorem v63959039 : checked 25 63959039 = true := by decide +kernel
theorem v31979519 : checked 24 31979519 = true := join 24 31979519 (by decide +kernel) v63959038 v63959039
theorem v15989759 : checked 23 15989759 = true := join 23 15989759 (by decide +kernel) v31979518 v31979519
theorem v7994879 : checked 22 7994879 = true := join 22 7994879 (by decide +kernel) v15989758 v15989759
theorem v3997439 : checked 21 3997439 = true := join 21 3997439 (by decide +kernel) v7994878 v7994879
theorem v1998719 : checked 20 1998719 = true := join 20 1998719 (by decide +kernel) v3997438 v3997439
theorem v999359 : checked 19 999359 = true := join 19 999359 (by decide +kernel) v1998718 v1998719
theorem v499679 : checked 18 499679 = true := join 18 499679 (by decide +kernel) v999358 v999359
theorem v249839 : checked 17 249839 = true := join 17 249839 (by decide +kernel) v499678 v499679
theorem v124919 : checked 16 124919 = true := join 16 124919 (by decide +kernel) v249838 v249839
theorem v62459 : checked 15 62459 = true := join 15 62459 (by decide +kernel) v124918 v124919
theorem v31229 : checked 14 31229 = true := join 14 31229 (by decide +kernel) v62458 v62459
theorem v15614 : checked 13 15614 = true := join 13 15614 (by decide +kernel) v31228 v31229
theorem v62460 : checked 15 62460 = true := by decide +kernel
theorem v124922 : checked 16 124922 = true := by decide +kernel
theorem v249846 : checked 17 249846 = true := by decide +kernel
theorem v499694 : checked 18 499694 = true := by decide +kernel
theorem v999390 : checked 19 999390 = true := by decide +kernel
theorem v1998782 : checked 20 1998782 = true := by decide +kernel
theorem v3997566 : checked 21 3997566 = true := by decide +kernel
theorem v7995134 : checked 22 7995134 = true := by decide +kernel
theorem v15990270 : checked 23 15990270 = true := by decide +kernel
theorem v31980542 : checked 24 31980542 = true := by decide +kernel
theorem v63961086 : checked 25 63961086 = true := by decide +kernel
theorem v127922174 : checked 26 127922174 = true := by decide +kernel
theorem v127922175 : checked 26 127922175 = true := by decide +kernel
theorem v63961087 : checked 25 63961087 = true := join 25 63961087 (by decide +kernel) v127922174 v127922175
theorem v31980543 : checked 24 31980543 = true := join 24 31980543 (by decide +kernel) v63961086 v63961087
theorem v15990271 : checked 23 15990271 = true := join 23 15990271 (by decide +kernel) v31980542 v31980543
theorem v7995135 : checked 22 7995135 = true := join 22 7995135 (by decide +kernel) v15990270 v15990271
theorem v3997567 : checked 21 3997567 = true := join 21 3997567 (by decide +kernel) v7995134 v7995135
theorem v1998783 : checked 20 1998783 = true := join 20 1998783 (by decide +kernel) v3997566 v3997567
theorem v999391 : checked 19 999391 = true := join 19 999391 (by decide +kernel) v1998782 v1998783
theorem v499695 : checked 18 499695 = true := join 18 499695 (by decide +kernel) v999390 v999391
theorem v249847 : checked 17 249847 = true := join 17 249847 (by decide +kernel) v499694 v499695
theorem v124923 : checked 16 124923 = true := join 16 124923 (by decide +kernel) v249846 v249847
theorem v62461 : checked 15 62461 = true := join 15 62461 (by decide +kernel) v124922 v124923
theorem v31230 : checked 14 31230 = true := join 14 31230 (by decide +kernel) v62460 v62461
theorem v124924 : checked 16 124924 = true := by decide +kernel
theorem v249850 : checked 17 249850 = true := by decide +kernel
theorem v499702 : checked 18 499702 = true := by decide +kernel
theorem v999406 : checked 19 999406 = true := by decide +kernel
theorem v1998814 : checked 20 1998814 = true := by decide +kernel
theorem v3997630 : checked 21 3997630 = true := by decide +kernel
theorem v7995262 : checked 22 7995262 = true := by decide +kernel
theorem v15990526 : checked 23 15990526 = true := by decide +kernel
theorem v31981054 : checked 24 31981054 = true := by decide +kernel
theorem v63962110 : checked 25 63962110 = true := by decide +kernel
theorem v127924222 : checked 26 127924222 = true := by decide +kernel
theorem v255848446 : checked 27 255848446 = true := by decide +kernel
theorem v255848447 : checked 27 255848447 = true := by decide +kernel
theorem v127924223 : checked 26 127924223 = true := join 26 127924223 (by decide +kernel) v255848446 v255848447
theorem v63962111 : checked 25 63962111 = true := join 25 63962111 (by decide +kernel) v127924222 v127924223
theorem v31981055 : checked 24 31981055 = true := join 24 31981055 (by decide +kernel) v63962110 v63962111
theorem v15990527 : checked 23 15990527 = true := join 23 15990527 (by decide +kernel) v31981054 v31981055
theorem v7995263 : checked 22 7995263 = true := join 22 7995263 (by decide +kernel) v15990526 v15990527
theorem v3997631 : checked 21 3997631 = true := join 21 3997631 (by decide +kernel) v7995262 v7995263
theorem v1998815 : checked 20 1998815 = true := join 20 1998815 (by decide +kernel) v3997630 v3997631
theorem v999407 : checked 19 999407 = true := join 19 999407 (by decide +kernel) v1998814 v1998815
theorem v499703 : checked 18 499703 = true := join 18 499703 (by decide +kernel) v999406 v999407
theorem v249851 : checked 17 249851 = true := join 17 249851 (by decide +kernel) v499702 v499703
theorem v124925 : checked 16 124925 = true := join 16 124925 (by decide +kernel) v249850 v249851
theorem v62462 : checked 15 62462 = true := join 15 62462 (by decide +kernel) v124924 v124925
theorem v249852 : checked 17 249852 = true := by decide +kernel
theorem v499706 : checked 18 499706 = true := by decide +kernel
theorem v999414 : checked 19 999414 = true := by decide +kernel
theorem v1998830 : checked 20 1998830 = true := by decide +kernel
theorem v3997662 : checked 21 3997662 = true := by decide +kernel
theorem v7995326 : checked 22 7995326 = true := by decide +kernel
theorem v15990654 : checked 23 15990654 = true := by decide +kernel
theorem v31981310 : checked 24 31981310 = true := by decide +kernel
theorem v63962622 : checked 25 63962622 = true := by decide +kernel
theorem v127925246 : checked 26 127925246 = true := by decide +kernel
theorem v255850494 : checked 27 255850494 = true := by decide +kernel
theorem v511700990 : checked 28 511700990 = true := by decide +kernel
theorem v511700991 : checked 28 511700991 = true := by decide +kernel
theorem v255850495 : checked 27 255850495 = true := join 27 255850495 (by decide +kernel) v511700990 v511700991
theorem v127925247 : checked 26 127925247 = true := join 26 127925247 (by decide +kernel) v255850494 v255850495
theorem v63962623 : checked 25 63962623 = true := join 25 63962623 (by decide +kernel) v127925246 v127925247
theorem v31981311 : checked 24 31981311 = true := join 24 31981311 (by decide +kernel) v63962622 v63962623
theorem v15990655 : checked 23 15990655 = true := join 23 15990655 (by decide +kernel) v31981310 v31981311
theorem v7995327 : checked 22 7995327 = true := join 22 7995327 (by decide +kernel) v15990654 v15990655
theorem v3997663 : checked 21 3997663 = true := join 21 3997663 (by decide +kernel) v7995326 v7995327
theorem v1998831 : checked 20 1998831 = true := join 20 1998831 (by decide +kernel) v3997662 v3997663
theorem v999415 : checked 19 999415 = true := join 19 999415 (by decide +kernel) v1998830 v1998831
theorem v499707 : checked 18 499707 = true := join 18 499707 (by decide +kernel) v999414 v999415
theorem v249853 : checked 17 249853 = true := join 17 249853 (by decide +kernel) v499706 v499707
theorem v124926 : checked 16 124926 = true := join 16 124926 (by decide +kernel) v249852 v249853
theorem v499708 : checked 18 499708 = true := by decide +kernel
theorem v999418 : checked 19 999418 = true := by decide +kernel
theorem v1998838 : checked 20 1998838 = true := by decide +kernel
theorem v3997678 : checked 21 3997678 = true := by decide +kernel
theorem v7995358 : checked 22 7995358 = true := by decide +kernel
theorem v15990718 : checked 23 15990718 = true := by decide +kernel
theorem v31981438 : checked 24 31981438 = true := by decide +kernel
theorem v63962878 : checked 25 63962878 = true := by decide +kernel
theorem v127925758 : checked 26 127925758 = true := by decide +kernel
theorem v255851518 : checked 27 255851518 = true := by decide +kernel
theorem v255851519 : checked 27 255851519 = true := by decide +kernel
theorem v127925759 : checked 26 127925759 = true := join 26 127925759 (by decide +kernel) v255851518 v255851519
theorem v63962879 : checked 25 63962879 = true := join 25 63962879 (by decide +kernel) v127925758 v127925759
theorem v31981439 : checked 24 31981439 = true := join 24 31981439 (by decide +kernel) v63962878 v63962879
theorem v15990719 : checked 23 15990719 = true := join 23 15990719 (by decide +kernel) v31981438 v31981439
theorem v7995359 : checked 22 7995359 = true := join 22 7995359 (by decide +kernel) v15990718 v15990719
theorem v3997679 : checked 21 3997679 = true := join 21 3997679 (by decide +kernel) v7995358 v7995359
theorem v1998839 : checked 20 1998839 = true := join 20 1998839 (by decide +kernel) v3997678 v3997679
theorem v999419 : checked 19 999419 = true := join 19 999419 (by decide +kernel) v1998838 v1998839
theorem v499709 : checked 18 499709 = true := join 18 499709 (by decide +kernel) v999418 v999419
theorem v249854 : checked 17 249854 = true := join 17 249854 (by decide +kernel) v499708 v499709
theorem v999420 : checked 19 999420 = true := by decide +kernel
theorem v1998842 : checked 20 1998842 = true := by decide +kernel
theorem v3997686 : checked 21 3997686 = true := by decide +kernel
theorem v7995374 : checked 22 7995374 = true := by decide +kernel
theorem v15990750 : checked 23 15990750 = true := by decide +kernel
theorem v15990751 : checked 23 15990751 = true := by decide +kernel
theorem v7995375 : checked 22 7995375 = true := join 22 7995375 (by decide +kernel) v15990750 v15990751
theorem v3997687 : checked 21 3997687 = true := join 21 3997687 (by decide +kernel) v7995374 v7995375
theorem v1998843 : checked 20 1998843 = true := join 20 1998843 (by decide +kernel) v3997686 v3997687
theorem v999421 : checked 19 999421 = true := join 19 999421 (by decide +kernel) v1998842 v1998843
theorem v499710 : checked 18 499710 = true := join 18 499710 (by decide +kernel) v999420 v999421
theorem v1998844 : checked 20 1998844 = true := by decide +kernel
theorem v3997690 : checked 21 3997690 = true := by decide +kernel
theorem v7995382 : checked 22 7995382 = true := by decide +kernel
theorem v15990766 : checked 23 15990766 = true := by decide +kernel
theorem v31981534 : checked 24 31981534 = true := by decide +kernel
theorem v63963070 : checked 25 63963070 = true := by decide +kernel
theorem v127926142 : checked 26 127926142 = true := by decide +kernel
theorem v255852286 : checked 27 255852286 = true := by decide +kernel
theorem v511704574 : checked 28 511704574 = true := by decide +kernel
theorem v511704575 : checked 28 511704575 = true := by decide +kernel
theorem v255852287 : checked 27 255852287 = true := join 27 255852287 (by decide +kernel) v511704574 v511704575
theorem v127926143 : checked 26 127926143 = true := join 26 127926143 (by decide +kernel) v255852286 v255852287
theorem v63963071 : checked 25 63963071 = true := join 25 63963071 (by decide +kernel) v127926142 v127926143
theorem v31981535 : checked 24 31981535 = true := join 24 31981535 (by decide +kernel) v63963070 v63963071
theorem v15990767 : checked 23 15990767 = true := join 23 15990767 (by decide +kernel) v31981534 v31981535
theorem v7995383 : checked 22 7995383 = true := join 22 7995383 (by decide +kernel) v15990766 v15990767
theorem v3997691 : checked 21 3997691 = true := join 21 3997691 (by decide +kernel) v7995382 v7995383
theorem v1998845 : checked 20 1998845 = true := join 20 1998845 (by decide +kernel) v3997690 v3997691
theorem v999422 : checked 19 999422 = true := join 19 999422 (by decide +kernel) v1998844 v1998845
theorem v3997692 : checked 21 3997692 = true := by decide +kernel
theorem v7995386 : checked 22 7995386 = true := by decide +kernel
theorem v7995387 : checked 22 7995387 = true := by decide +kernel
theorem v3997693 : checked 21 3997693 = true := join 21 3997693 (by decide +kernel) v7995386 v7995387
theorem v1998846 : checked 20 1998846 = true := join 20 1998846 (by decide +kernel) v3997692 v3997693
theorem v7995388 : checked 22 7995388 = true := by decide +kernel
theorem v15990778 : checked 23 15990778 = true := by decide +kernel
theorem v31981558 : checked 24 31981558 = true := by decide +kernel
theorem v31981559 : checked 24 31981559 = true := by decide +kernel
theorem v15990779 : checked 23 15990779 = true := join 23 15990779 (by decide +kernel) v31981558 v31981559
theorem v7995389 : checked 22 7995389 = true := join 22 7995389 (by decide +kernel) v15990778 v15990779
theorem v3997694 : checked 21 3997694 = true := join 21 3997694 (by decide +kernel) v7995388 v7995389
theorem v15990780 : checked 23 15990780 = true := by decide +kernel
theorem v15990781 : checked 23 15990781 = true := by decide +kernel
theorem v7995390 : checked 22 7995390 = true := join 22 7995390 (by decide +kernel) v15990780 v15990781
theorem v31981564 : checked 24 31981564 = true := by decide +kernel
theorem v63963130 : checked 25 63963130 = true := by decide +kernel
theorem v63963131 : checked 25 63963131 = true := by decide +kernel
theorem v31981565 : checked 24 31981565 = true := join 24 31981565 (by decide +kernel) v63963130 v63963131
theorem v15990782 : checked 23 15990782 = true := join 23 15990782 (by decide +kernel) v31981564 v31981565
theorem v31981566 : checked 24 31981566 = true := by decide +kernel
theorem v63963134 : checked 25 63963134 = true := by decide +kernel
theorem v127926270 : checked 26 127926270 = true := by decide +kernel
theorem v255852542 : checked 27 255852542 = true := by decide +kernel
theorem v511705086 : checked 28 511705086 = true := by decide +kernel
theorem v1023410174 : checked 29 1023410174 = true := by decide +kernel
theorem v2046820350 : checked 30 2046820350 = true := by decide +kernel
theorem v4093640702 : checked 31 4093640702 = true := by decide +kernel
theorem v8187281406 : checked 32 8187281406 = true := by decide +kernel
theorem v16374562814 : checked 33 16374562814 = true := by decide +kernel
theorem v32749125630 : checked 34 32749125630 = true := by decide +kernel
theorem v65498251262 : checked 35 65498251262 = true := by decide +kernel
theorem v130996502526 : checked 36 130996502526 = true := by decide +kernel
theorem v261993005054 : checked 37 261993005054 = true := by decide +kernel
theorem v523986010110 : checked 38 523986010110 = true := by decide +kernel
theorem v1047972020222 : checked 39 1047972020222 = true := by decide +kernel
theorem v2095944040446 : checked 40 2095944040446 = true := by decide +kernel
theorem v4191888080894 : checked 41 4191888080894 = true := by decide +kernel
theorem v8383776161790 : checked 42 8383776161790 = true := by decide +kernel
theorem v16767552323582 : checked 43 16767552323582 = true := by decide +kernel
theorem v33535104647166 : checked 44 33535104647166 = true := by decide +kernel
theorem v67070209294334 : checked 45 67070209294334 = true := by decide +kernel
theorem v134140418588670 : checked 46 134140418588670 = true := by decide +kernel
theorem v268280837177342 : checked 47 268280837177342 = true := by decide +kernel
theorem v536561674354686 : checked 48 536561674354686 = true := by decide +kernel
theorem v536561674354687 : checked 48 536561674354687 = true := by decide +kernel
theorem v268280837177343 : checked 47 268280837177343 = true := join 47 268280837177343 (by decide +kernel) v536561674354686 v536561674354687
theorem v134140418588671 : checked 46 134140418588671 = true := join 46 134140418588671 (by decide +kernel) v268280837177342 v268280837177343
theorem v67070209294335 : checked 45 67070209294335 = true := join 45 67070209294335 (by decide +kernel) v134140418588670 v134140418588671
theorem v33535104647167 : checked 44 33535104647167 = true := join 44 33535104647167 (by decide +kernel) v67070209294334 v67070209294335
theorem v16767552323583 : checked 43 16767552323583 = true := join 43 16767552323583 (by decide +kernel) v33535104647166 v33535104647167
theorem v8383776161791 : checked 42 8383776161791 = true := join 42 8383776161791 (by decide +kernel) v16767552323582 v16767552323583
theorem v4191888080895 : checked 41 4191888080895 = true := join 41 4191888080895 (by decide +kernel) v8383776161790 v8383776161791
theorem v2095944040447 : checked 40 2095944040447 = true := join 40 2095944040447 (by decide +kernel) v4191888080894 v4191888080895
theorem v1047972020223 : checked 39 1047972020223 = true := join 39 1047972020223 (by decide +kernel) v2095944040446 v2095944040447
theorem v523986010111 : checked 38 523986010111 = true := join 38 523986010111 (by decide +kernel) v1047972020222 v1047972020223
theorem v261993005055 : checked 37 261993005055 = true := join 37 261993005055 (by decide +kernel) v523986010110 v523986010111
theorem v130996502527 : checked 36 130996502527 = true := join 36 130996502527 (by decide +kernel) v261993005054 v261993005055
theorem v65498251263 : checked 35 65498251263 = true := join 35 65498251263 (by decide +kernel) v130996502526 v130996502527
theorem v32749125631 : checked 34 32749125631 = true := join 34 32749125631 (by decide +kernel) v65498251262 v65498251263
theorem v16374562815 : checked 33 16374562815 = true := join 33 16374562815 (by decide +kernel) v32749125630 v32749125631
theorem v8187281407 : checked 32 8187281407 = true := join 32 8187281407 (by decide +kernel) v16374562814 v16374562815
theorem v4093640703 : checked 31 4093640703 = true := join 31 4093640703 (by decide +kernel) v8187281406 v8187281407
theorem v2046820351 : checked 30 2046820351 = true := join 30 2046820351 (by decide +kernel) v4093640702 v4093640703
theorem v1023410175 : checked 29 1023410175 = true := join 29 1023410175 (by decide +kernel) v2046820350 v2046820351
theorem v511705087 : checked 28 511705087 = true := join 28 511705087 (by decide +kernel) v1023410174 v1023410175
theorem v255852543 : checked 27 255852543 = true := join 27 255852543 (by decide +kernel) v511705086 v511705087
theorem v127926271 : checked 26 127926271 = true := join 26 127926271 (by decide +kernel) v255852542 v255852543
theorem v63963135 : checked 25 63963135 = true := join 25 63963135 (by decide +kernel) v127926270 v127926271
theorem v31981567 : checked 24 31981567 = true := join 24 31981567 (by decide +kernel) v63963134 v63963135
theorem v15990783 : checked 23 15990783 = true := join 23 15990783 (by decide +kernel) v31981566 v31981567
theorem v7995391 : checked 22 7995391 = true := join 22 7995391 (by decide +kernel) v15990782 v15990783
theorem v3997695 : checked 21 3997695 = true := join 21 3997695 (by decide +kernel) v7995390 v7995391
theorem v1998847 : checked 20 1998847 = true := join 20 1998847 (by decide +kernel) v3997694 v3997695
theorem v999423 : checked 19 999423 = true := join 19 999423 (by decide +kernel) v1998846 v1998847
theorem v499711 : checked 18 499711 = true := join 18 499711 (by decide +kernel) v999422 v999423
theorem v249855 : checked 17 249855 = true := join 17 249855 (by decide +kernel) v499710 v499711
theorem v124927 : checked 16 124927 = true := join 16 124927 (by decide +kernel) v249854 v249855
theorem v62463 : checked 15 62463 = true := join 15 62463 (by decide +kernel) v124926 v124927
theorem v31231 : checked 14 31231 = true := join 14 31231 (by decide +kernel) v62462 v62463
theorem v15615 : checked 13 15615 = true := join 13 15615 (by decide +kernel) v31230 v31231
theorem v7807 : checked 12 7807 = true := join 12 7807 (by decide +kernel) v15614 v15615
theorem v3903 : checked 11 3903 = true := join 11 3903 (by decide +kernel) v7806 v7807
theorem v488 : checked 8 488 = true := by decide +kernel
theorem v978 : checked 9 978 = true := by decide +kernel
theorem v1958 : checked 10 1958 = true := by decide +kernel
theorem v3918 : checked 11 3918 = true := by decide +kernel
theorem v7838 : checked 12 7838 = true := by decide +kernel
theorem v15678 : checked 13 15678 = true := by decide +kernel
theorem v31358 : checked 14 31358 = true := by decide +kernel
theorem v62718 : checked 15 62718 = true := by decide +kernel
theorem v125438 : checked 16 125438 = true := by decide +kernel
theorem v250878 : checked 17 250878 = true := by decide +kernel
theorem v501758 : checked 18 501758 = true := by decide +kernel
theorem v1003518 : checked 19 1003518 = true := by decide +kernel
theorem v2007038 : checked 20 2007038 = true := by decide +kernel
theorem v4014078 : checked 21 4014078 = true := by decide +kernel
theorem v8028158 : checked 22 8028158 = true := by decide +kernel
theorem v16056318 : checked 23 16056318 = true := by decide +kernel
theorem v16056319 : checked 23 16056319 = true := by decide +kernel
theorem v8028159 : checked 22 8028159 = true := join 22 8028159 (by decide +kernel) v16056318 v16056319
theorem v4014079 : checked 21 4014079 = true := join 21 4014079 (by decide +kernel) v8028158 v8028159
theorem v2007039 : checked 20 2007039 = true := join 20 2007039 (by decide +kernel) v4014078 v4014079
theorem v1003519 : checked 19 1003519 = true := join 19 1003519 (by decide +kernel) v2007038 v2007039
theorem v501759 : checked 18 501759 = true := join 18 501759 (by decide +kernel) v1003518 v1003519
theorem v250879 : checked 17 250879 = true := join 17 250879 (by decide +kernel) v501758 v501759
theorem v125439 : checked 16 125439 = true := join 16 125439 (by decide +kernel) v250878 v250879
theorem v62719 : checked 15 62719 = true := join 15 62719 (by decide +kernel) v125438 v125439
theorem v31359 : checked 14 31359 = true := join 14 31359 (by decide +kernel) v62718 v62719
theorem v15679 : checked 13 15679 = true := join 13 15679 (by decide +kernel) v31358 v31359
theorem v7839 : checked 12 7839 = true := join 12 7839 (by decide +kernel) v15678 v15679
theorem v3919 : checked 11 3919 = true := join 11 3919 (by decide +kernel) v7838 v7839
theorem v1959 : checked 10 1959 = true := join 10 1959 (by decide +kernel) v3918 v3919
theorem v979 : checked 9 979 = true := join 9 979 (by decide +kernel) v1958 v1959
theorem v489 : checked 8 489 = true := join 8 489 (by decide +kernel) v978 v979
theorem v244 : checked 7 244 = true := join 7 244 (by decide +kernel) v488 v489

end Erdos789

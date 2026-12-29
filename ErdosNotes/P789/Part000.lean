import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v16 : checked 4 16 = true := by decide +kernel
theorem v34 : checked 5 34 = true := by decide +kernel
theorem v70 : checked 6 70 = true := by decide +kernel
theorem v142 : checked 7 142 = true := by decide +kernel
theorem v286 : checked 8 286 = true := by decide +kernel
theorem v574 : checked 9 574 = true := by decide +kernel
theorem v1150 : checked 10 1150 = true := by decide +kernel
theorem v2302 : checked 11 2302 = true := by decide +kernel
theorem v4606 : checked 12 4606 = true := by decide +kernel
theorem v9214 : checked 13 9214 = true := by decide +kernel
theorem v18430 : checked 14 18430 = true := by decide +kernel
theorem v36862 : checked 15 36862 = true := by decide +kernel
theorem v73726 : checked 16 73726 = true := by decide +kernel
theorem v147454 : checked 17 147454 = true := by decide +kernel
theorem v294910 : checked 18 294910 = true := by decide +kernel
theorem v589822 : checked 19 589822 = true := by decide +kernel
theorem v1179646 : checked 20 1179646 = true := by decide +kernel
theorem v2359294 : checked 21 2359294 = true := by decide +kernel
theorem v4718590 : checked 22 4718590 = true := by decide +kernel
theorem v9437182 : checked 23 9437182 = true := by decide +kernel
theorem v18874366 : checked 24 18874366 = true := by decide +kernel
theorem v37748734 : checked 25 37748734 = true := by decide +kernel
theorem v75497470 : checked 26 75497470 = true := by decide +kernel
theorem v150994942 : checked 27 150994942 = true := by decide +kernel
theorem v301989886 : checked 28 301989886 = true := by decide +kernel
theorem v603979774 : checked 29 603979774 = true := by decide +kernel
theorem v1207959550 : checked 30 1207959550 = true := by decide +kernel
theorem v2415919102 : checked 31 2415919102 = true := by decide +kernel
theorem v4831838206 : checked 32 4831838206 = true := by decide +kernel
theorem v4831838207 : checked 32 4831838207 = true := by decide +kernel
theorem v2415919103 : checked 31 2415919103 = true := join 31 2415919103 (by decide +kernel) v4831838206 v4831838207
theorem v1207959551 : checked 30 1207959551 = true := join 30 1207959551 (by decide +kernel) v2415919102 v2415919103
theorem v603979775 : checked 29 603979775 = true := join 29 603979775 (by decide +kernel) v1207959550 v1207959551
theorem v301989887 : checked 28 301989887 = true := join 28 301989887 (by decide +kernel) v603979774 v603979775
theorem v150994943 : checked 27 150994943 = true := join 27 150994943 (by decide +kernel) v301989886 v301989887
theorem v75497471 : checked 26 75497471 = true := join 26 75497471 (by decide +kernel) v150994942 v150994943
theorem v37748735 : checked 25 37748735 = true := join 25 37748735 (by decide +kernel) v75497470 v75497471
theorem v18874367 : checked 24 18874367 = true := join 24 18874367 (by decide +kernel) v37748734 v37748735
theorem v9437183 : checked 23 9437183 = true := join 23 9437183 (by decide +kernel) v18874366 v18874367
theorem v4718591 : checked 22 4718591 = true := join 22 4718591 (by decide +kernel) v9437182 v9437183
theorem v2359295 : checked 21 2359295 = true := join 21 2359295 (by decide +kernel) v4718590 v4718591
theorem v1179647 : checked 20 1179647 = true := join 20 1179647 (by decide +kernel) v2359294 v2359295
theorem v589823 : checked 19 589823 = true := join 19 589823 (by decide +kernel) v1179646 v1179647
theorem v294911 : checked 18 294911 = true := join 18 294911 (by decide +kernel) v589822 v589823
theorem v147455 : checked 17 147455 = true := join 17 147455 (by decide +kernel) v294910 v294911
theorem v73727 : checked 16 73727 = true := join 16 73727 (by decide +kernel) v147454 v147455
theorem v36863 : checked 15 36863 = true := join 15 36863 (by decide +kernel) v73726 v73727
theorem v18431 : checked 14 18431 = true := join 14 18431 (by decide +kernel) v36862 v36863
theorem v9215 : checked 13 9215 = true := join 13 9215 (by decide +kernel) v18430 v18431
theorem v4607 : checked 12 4607 = true := join 12 4607 (by decide +kernel) v9214 v9215
theorem v2303 : checked 11 2303 = true := join 11 2303 (by decide +kernel) v4606 v4607
theorem v1151 : checked 10 1151 = true := join 10 1151 (by decide +kernel) v2302 v2303
theorem v575 : checked 9 575 = true := join 9 575 (by decide +kernel) v1150 v1151
theorem v287 : checked 8 287 = true := join 8 287 (by decide +kernel) v574 v575
theorem v143 : checked 7 143 = true := join 7 143 (by decide +kernel) v286 v287
theorem v71 : checked 6 71 = true := join 6 71 (by decide +kernel) v142 v143
theorem v35 : checked 5 35 = true := join 5 35 (by decide +kernel) v70 v71
theorem v17 : checked 4 17 = true := join 4 17 (by decide +kernel) v34 v35
theorem v8 : checked 3 8 = true := join 3 8 (by decide +kernel) v16 v17
theorem v36 : checked 5 36 = true := by decide +kernel
theorem v74 : checked 6 74 = true := by decide +kernel
theorem v150 : checked 7 150 = true := by decide +kernel
theorem v302 : checked 8 302 = true := by decide +kernel
theorem v606 : checked 9 606 = true := by decide +kernel
theorem v1214 : checked 10 1214 = true := by decide +kernel
theorem v2430 : checked 11 2430 = true := by decide +kernel
theorem v4862 : checked 12 4862 = true := by decide +kernel
theorem v9726 : checked 13 9726 = true := by decide +kernel
theorem v19454 : checked 14 19454 = true := by decide +kernel
theorem v38910 : checked 15 38910 = true := by decide +kernel
theorem v77822 : checked 16 77822 = true := by decide +kernel
theorem v155646 : checked 17 155646 = true := by decide +kernel
theorem v311294 : checked 18 311294 = true := by decide +kernel
theorem v622590 : checked 19 622590 = true := by decide +kernel
theorem v1245182 : checked 20 1245182 = true := by decide +kernel
theorem v2490366 : checked 21 2490366 = true := by decide +kernel
theorem v4980734 : checked 22 4980734 = true := by decide +kernel
theorem v9961470 : checked 23 9961470 = true := by decide +kernel
theorem v19922942 : checked 24 19922942 = true := by decide +kernel
theorem v39845886 : checked 25 39845886 = true := by decide +kernel
theorem v79691774 : checked 26 79691774 = true := by decide +kernel
theorem v159383550 : checked 27 159383550 = true := by decide +kernel
theorem v318767102 : checked 28 318767102 = true := by decide +kernel
theorem v637534206 : checked 29 637534206 = true := by decide +kernel
theorem v1275068414 : checked 30 1275068414 = true := by decide +kernel
theorem v2550136830 : checked 31 2550136830 = true := by decide +kernel
theorem v2550136831 : checked 31 2550136831 = true := by decide +kernel
theorem v1275068415 : checked 30 1275068415 = true := join 30 1275068415 (by decide +kernel) v2550136830 v2550136831
theorem v637534207 : checked 29 637534207 = true := join 29 637534207 (by decide +kernel) v1275068414 v1275068415
theorem v318767103 : checked 28 318767103 = true := join 28 318767103 (by decide +kernel) v637534206 v637534207
theorem v159383551 : checked 27 159383551 = true := join 27 159383551 (by decide +kernel) v318767102 v318767103
theorem v79691775 : checked 26 79691775 = true := join 26 79691775 (by decide +kernel) v159383550 v159383551
theorem v39845887 : checked 25 39845887 = true := join 25 39845887 (by decide +kernel) v79691774 v79691775
theorem v19922943 : checked 24 19922943 = true := join 24 19922943 (by decide +kernel) v39845886 v39845887
theorem v9961471 : checked 23 9961471 = true := join 23 9961471 (by decide +kernel) v19922942 v19922943
theorem v4980735 : checked 22 4980735 = true := join 22 4980735 (by decide +kernel) v9961470 v9961471
theorem v2490367 : checked 21 2490367 = true := join 21 2490367 (by decide +kernel) v4980734 v4980735
theorem v1245183 : checked 20 1245183 = true := join 20 1245183 (by decide +kernel) v2490366 v2490367
theorem v622591 : checked 19 622591 = true := join 19 622591 (by decide +kernel) v1245182 v1245183
theorem v311295 : checked 18 311295 = true := join 18 311295 (by decide +kernel) v622590 v622591
theorem v155647 : checked 17 155647 = true := join 17 155647 (by decide +kernel) v311294 v311295
theorem v77823 : checked 16 77823 = true := join 16 77823 (by decide +kernel) v155646 v155647
theorem v38911 : checked 15 38911 = true := join 15 38911 (by decide +kernel) v77822 v77823
theorem v19455 : checked 14 19455 = true := join 14 19455 (by decide +kernel) v38910 v38911
theorem v9727 : checked 13 9727 = true := join 13 9727 (by decide +kernel) v19454 v19455
theorem v4863 : checked 12 4863 = true := join 12 4863 (by decide +kernel) v9726 v9727
theorem v2431 : checked 11 2431 = true := join 11 2431 (by decide +kernel) v4862 v4863
theorem v1215 : checked 10 1215 = true := join 10 1215 (by decide +kernel) v2430 v2431
theorem v607 : checked 9 607 = true := join 9 607 (by decide +kernel) v1214 v1215
theorem v303 : checked 8 303 = true := join 8 303 (by decide +kernel) v606 v607
theorem v151 : checked 7 151 = true := join 7 151 (by decide +kernel) v302 v303
theorem v75 : checked 6 75 = true := join 6 75 (by decide +kernel) v150 v151
theorem v37 : checked 5 37 = true := join 5 37 (by decide +kernel) v74 v75
theorem v18 : checked 4 18 = true := join 4 18 (by decide +kernel) v36 v37
theorem v76 : checked 6 76 = true := by decide +kernel
theorem v154 : checked 7 154 = true := by decide +kernel
theorem v310 : checked 8 310 = true := by decide +kernel
theorem v622 : checked 9 622 = true := by decide +kernel
theorem v1246 : checked 10 1246 = true := by decide +kernel
theorem v2494 : checked 11 2494 = true := by decide +kernel
theorem v4990 : checked 12 4990 = true := by decide +kernel
theorem v9982 : checked 13 9982 = true := by decide +kernel
theorem v19966 : checked 14 19966 = true := by decide +kernel
theorem v39934 : checked 15 39934 = true := by decide +kernel
theorem v79870 : checked 16 79870 = true := by decide +kernel
theorem v159742 : checked 17 159742 = true := by decide +kernel
theorem v319486 : checked 18 319486 = true := by decide +kernel
theorem v638974 : checked 19 638974 = true := by decide +kernel
theorem v1277950 : checked 20 1277950 = true := by decide +kernel
theorem v2555902 : checked 21 2555902 = true := by decide +kernel
theorem v5111806 : checked 22 5111806 = true := by decide +kernel
theorem v10223614 : checked 23 10223614 = true := by decide +kernel
theorem v20447230 : checked 24 20447230 = true := by decide +kernel
theorem v40894462 : checked 25 40894462 = true := by decide +kernel
theorem v81788926 : checked 26 81788926 = true := by decide +kernel
theorem v163577854 : checked 27 163577854 = true := by decide +kernel
theorem v327155710 : checked 28 327155710 = true := by decide +kernel
theorem v654311422 : checked 29 654311422 = true := by decide +kernel
theorem v1308622846 : checked 30 1308622846 = true := by decide +kernel
theorem v2617245694 : checked 31 2617245694 = true := by decide +kernel
theorem v2617245695 : checked 31 2617245695 = true := by decide +kernel
theorem v1308622847 : checked 30 1308622847 = true := join 30 1308622847 (by decide +kernel) v2617245694 v2617245695
theorem v654311423 : checked 29 654311423 = true := join 29 654311423 (by decide +kernel) v1308622846 v1308622847
theorem v327155711 : checked 28 327155711 = true := join 28 327155711 (by decide +kernel) v654311422 v654311423
theorem v163577855 : checked 27 163577855 = true := join 27 163577855 (by decide +kernel) v327155710 v327155711
theorem v81788927 : checked 26 81788927 = true := join 26 81788927 (by decide +kernel) v163577854 v163577855
theorem v40894463 : checked 25 40894463 = true := join 25 40894463 (by decide +kernel) v81788926 v81788927
theorem v20447231 : checked 24 20447231 = true := join 24 20447231 (by decide +kernel) v40894462 v40894463
theorem v10223615 : checked 23 10223615 = true := join 23 10223615 (by decide +kernel) v20447230 v20447231
theorem v5111807 : checked 22 5111807 = true := join 22 5111807 (by decide +kernel) v10223614 v10223615
theorem v2555903 : checked 21 2555903 = true := join 21 2555903 (by decide +kernel) v5111806 v5111807
theorem v1277951 : checked 20 1277951 = true := join 20 1277951 (by decide +kernel) v2555902 v2555903
theorem v638975 : checked 19 638975 = true := join 19 638975 (by decide +kernel) v1277950 v1277951
theorem v319487 : checked 18 319487 = true := join 18 319487 (by decide +kernel) v638974 v638975
theorem v159743 : checked 17 159743 = true := join 17 159743 (by decide +kernel) v319486 v319487
theorem v79871 : checked 16 79871 = true := join 16 79871 (by decide +kernel) v159742 v159743
theorem v39935 : checked 15 39935 = true := join 15 39935 (by decide +kernel) v79870 v79871
theorem v19967 : checked 14 19967 = true := join 14 19967 (by decide +kernel) v39934 v39935
theorem v9983 : checked 13 9983 = true := join 13 9983 (by decide +kernel) v19966 v19967
theorem v4991 : checked 12 4991 = true := join 12 4991 (by decide +kernel) v9982 v9983
theorem v2495 : checked 11 2495 = true := join 11 2495 (by decide +kernel) v4990 v4991
theorem v1247 : checked 10 1247 = true := join 10 1247 (by decide +kernel) v2494 v2495
theorem v623 : checked 9 623 = true := join 9 623 (by decide +kernel) v1246 v1247
theorem v311 : checked 8 311 = true := join 8 311 (by decide +kernel) v622 v623
theorem v155 : checked 7 155 = true := join 7 155 (by decide +kernel) v310 v311
theorem v77 : checked 6 77 = true := join 6 77 (by decide +kernel) v154 v155
theorem v38 : checked 5 38 = true := join 5 38 (by decide +kernel) v76 v77
theorem v156 : checked 7 156 = true := by decide +kernel
theorem v314 : checked 8 314 = true := by decide +kernel
theorem v630 : checked 9 630 = true := by decide +kernel
theorem v1262 : checked 10 1262 = true := by decide +kernel
theorem v2526 : checked 11 2526 = true := by decide +kernel
theorem v5054 : checked 12 5054 = true := by decide +kernel
theorem v10110 : checked 13 10110 = true := by decide +kernel
theorem v20222 : checked 14 20222 = true := by decide +kernel
theorem v40446 : checked 15 40446 = true := by decide +kernel
theorem v80894 : checked 16 80894 = true := by decide +kernel
theorem v161790 : checked 17 161790 = true := by decide +kernel
theorem v323582 : checked 18 323582 = true := by decide +kernel
theorem v647166 : checked 19 647166 = true := by decide +kernel
theorem v1294334 : checked 20 1294334 = true := by decide +kernel
theorem v2588670 : checked 21 2588670 = true := by decide +kernel
theorem v5177342 : checked 22 5177342 = true := by decide +kernel
theorem v10354686 : checked 23 10354686 = true := by decide +kernel
theorem v20709374 : checked 24 20709374 = true := by decide +kernel
theorem v41418750 : checked 25 41418750 = true := by decide +kernel
theorem v82837502 : checked 26 82837502 = true := by decide +kernel
theorem v165675006 : checked 27 165675006 = true := by decide +kernel
theorem v331350014 : checked 28 331350014 = true := by decide +kernel
theorem v331350015 : checked 28 331350015 = true := by decide +kernel
theorem v165675007 : checked 27 165675007 = true := join 27 165675007 (by decide +kernel) v331350014 v331350015
theorem v82837503 : checked 26 82837503 = true := join 26 82837503 (by decide +kernel) v165675006 v165675007
theorem v41418751 : checked 25 41418751 = true := join 25 41418751 (by decide +kernel) v82837502 v82837503
theorem v20709375 : checked 24 20709375 = true := join 24 20709375 (by decide +kernel) v41418750 v41418751
theorem v10354687 : checked 23 10354687 = true := join 23 10354687 (by decide +kernel) v20709374 v20709375
theorem v5177343 : checked 22 5177343 = true := join 22 5177343 (by decide +kernel) v10354686 v10354687
theorem v2588671 : checked 21 2588671 = true := join 21 2588671 (by decide +kernel) v5177342 v5177343
theorem v1294335 : checked 20 1294335 = true := join 20 1294335 (by decide +kernel) v2588670 v2588671
theorem v647167 : checked 19 647167 = true := join 19 647167 (by decide +kernel) v1294334 v1294335
theorem v323583 : checked 18 323583 = true := join 18 323583 (by decide +kernel) v647166 v647167
theorem v161791 : checked 17 161791 = true := join 17 161791 (by decide +kernel) v323582 v323583
theorem v80895 : checked 16 80895 = true := join 16 80895 (by decide +kernel) v161790 v161791
theorem v40447 : checked 15 40447 = true := join 15 40447 (by decide +kernel) v80894 v80895
theorem v20223 : checked 14 20223 = true := join 14 20223 (by decide +kernel) v40446 v40447
theorem v10111 : checked 13 10111 = true := join 13 10111 (by decide +kernel) v20222 v20223
theorem v5055 : checked 12 5055 = true := join 12 5055 (by decide +kernel) v10110 v10111
theorem v2527 : checked 11 2527 = true := join 11 2527 (by decide +kernel) v5054 v5055
theorem v1263 : checked 10 1263 = true := join 10 1263 (by decide +kernel) v2526 v2527
theorem v631 : checked 9 631 = true := join 9 631 (by decide +kernel) v1262 v1263
theorem v315 : checked 8 315 = true := join 8 315 (by decide +kernel) v630 v631
theorem v157 : checked 7 157 = true := join 7 157 (by decide +kernel) v314 v315
theorem v78 : checked 6 78 = true := join 6 78 (by decide +kernel) v156 v157
theorem v316 : checked 8 316 = true := by decide +kernel
theorem v634 : checked 9 634 = true := by decide +kernel
theorem v1270 : checked 10 1270 = true := by decide +kernel
theorem v2542 : checked 11 2542 = true := by decide +kernel
theorem v5086 : checked 12 5086 = true := by decide +kernel
theorem v10174 : checked 13 10174 = true := by decide +kernel
theorem v20350 : checked 14 20350 = true := by decide +kernel
theorem v40702 : checked 15 40702 = true := by decide +kernel
theorem v81406 : checked 16 81406 = true := by decide +kernel
theorem v162814 : checked 17 162814 = true := by decide +kernel
theorem v325630 : checked 18 325630 = true := by decide +kernel
theorem v651262 : checked 19 651262 = true := by decide +kernel
theorem v1302526 : checked 20 1302526 = true := by decide +kernel
theorem v2605054 : checked 21 2605054 = true := by decide +kernel
theorem v5210110 : checked 22 5210110 = true := by decide +kernel
theorem v10420222 : checked 23 10420222 = true := by decide +kernel
theorem v20840446 : checked 24 20840446 = true := by decide +kernel
theorem v41680894 : checked 25 41680894 = true := by decide +kernel
theorem v83361790 : checked 26 83361790 = true := by decide +kernel
theorem v166723582 : checked 27 166723582 = true := by decide +kernel
theorem v333447166 : checked 28 333447166 = true := by decide +kernel
theorem v666894334 : checked 29 666894334 = true := by decide +kernel
theorem v1333788670 : checked 30 1333788670 = true := by decide +kernel
theorem v1333788671 : checked 30 1333788671 = true := by decide +kernel
theorem v666894335 : checked 29 666894335 = true := join 29 666894335 (by decide +kernel) v1333788670 v1333788671
theorem v333447167 : checked 28 333447167 = true := join 28 333447167 (by decide +kernel) v666894334 v666894335
theorem v166723583 : checked 27 166723583 = true := join 27 166723583 (by decide +kernel) v333447166 v333447167
theorem v83361791 : checked 26 83361791 = true := join 26 83361791 (by decide +kernel) v166723582 v166723583
theorem v41680895 : checked 25 41680895 = true := join 25 41680895 (by decide +kernel) v83361790 v83361791
theorem v20840447 : checked 24 20840447 = true := join 24 20840447 (by decide +kernel) v41680894 v41680895
theorem v10420223 : checked 23 10420223 = true := join 23 10420223 (by decide +kernel) v20840446 v20840447
theorem v5210111 : checked 22 5210111 = true := join 22 5210111 (by decide +kernel) v10420222 v10420223
theorem v2605055 : checked 21 2605055 = true := join 21 2605055 (by decide +kernel) v5210110 v5210111
theorem v1302527 : checked 20 1302527 = true := join 20 1302527 (by decide +kernel) v2605054 v2605055
theorem v651263 : checked 19 651263 = true := join 19 651263 (by decide +kernel) v1302526 v1302527
theorem v325631 : checked 18 325631 = true := join 18 325631 (by decide +kernel) v651262 v651263
theorem v162815 : checked 17 162815 = true := join 17 162815 (by decide +kernel) v325630 v325631
theorem v81407 : checked 16 81407 = true := join 16 81407 (by decide +kernel) v162814 v162815
theorem v40703 : checked 15 40703 = true := join 15 40703 (by decide +kernel) v81406 v81407
theorem v20351 : checked 14 20351 = true := join 14 20351 (by decide +kernel) v40702 v40703
theorem v10175 : checked 13 10175 = true := join 13 10175 (by decide +kernel) v20350 v20351
theorem v5087 : checked 12 5087 = true := join 12 5087 (by decide +kernel) v10174 v10175
theorem v2543 : checked 11 2543 = true := join 11 2543 (by decide +kernel) v5086 v5087
theorem v1271 : checked 10 1271 = true := join 10 1271 (by decide +kernel) v2542 v2543
theorem v635 : checked 9 635 = true := join 9 635 (by decide +kernel) v1270 v1271
theorem v317 : checked 8 317 = true := join 8 317 (by decide +kernel) v634 v635
theorem v158 : checked 7 158 = true := join 7 158 (by decide +kernel) v316 v317
theorem v636 : checked 9 636 = true := by decide +kernel
theorem v1274 : checked 10 1274 = true := by decide +kernel
theorem v2550 : checked 11 2550 = true := by decide +kernel
theorem v5102 : checked 12 5102 = true := by decide +kernel
theorem v10206 : checked 13 10206 = true := by decide +kernel
theorem v20414 : checked 14 20414 = true := by decide +kernel
theorem v40830 : checked 15 40830 = true := by decide +kernel
theorem v81662 : checked 16 81662 = true := by decide +kernel
theorem v163326 : checked 17 163326 = true := by decide +kernel
theorem v326654 : checked 18 326654 = true := by decide +kernel
theorem v653310 : checked 19 653310 = true := by decide +kernel
theorem v1306622 : checked 20 1306622 = true := by decide +kernel
theorem v2613246 : checked 21 2613246 = true := by decide +kernel
theorem v5226494 : checked 22 5226494 = true := by decide +kernel
theorem v10452990 : checked 23 10452990 = true := by decide +kernel
theorem v20905982 : checked 24 20905982 = true := by decide +kernel
theorem v20905983 : checked 24 20905983 = true := by decide +kernel
theorem v10452991 : checked 23 10452991 = true := join 23 10452991 (by decide +kernel) v20905982 v20905983
theorem v5226495 : checked 22 5226495 = true := join 22 5226495 (by decide +kernel) v10452990 v10452991
theorem v2613247 : checked 21 2613247 = true := join 21 2613247 (by decide +kernel) v5226494 v5226495
theorem v1306623 : checked 20 1306623 = true := join 20 1306623 (by decide +kernel) v2613246 v2613247
theorem v653311 : checked 19 653311 = true := join 19 653311 (by decide +kernel) v1306622 v1306623
theorem v326655 : checked 18 326655 = true := join 18 326655 (by decide +kernel) v653310 v653311
theorem v163327 : checked 17 163327 = true := join 17 163327 (by decide +kernel) v326654 v326655
theorem v81663 : checked 16 81663 = true := join 16 81663 (by decide +kernel) v163326 v163327
theorem v40831 : checked 15 40831 = true := join 15 40831 (by decide +kernel) v81662 v81663
theorem v20415 : checked 14 20415 = true := join 14 20415 (by decide +kernel) v40830 v40831
theorem v10207 : checked 13 10207 = true := join 13 10207 (by decide +kernel) v20414 v20415
theorem v5103 : checked 12 5103 = true := join 12 5103 (by decide +kernel) v10206 v10207
theorem v2551 : checked 11 2551 = true := join 11 2551 (by decide +kernel) v5102 v5103
theorem v1275 : checked 10 1275 = true := join 10 1275 (by decide +kernel) v2550 v2551
theorem v637 : checked 9 637 = true := join 9 637 (by decide +kernel) v1274 v1275
theorem v318 : checked 8 318 = true := join 8 318 (by decide +kernel) v636 v637
theorem v1276 : checked 10 1276 = true := by decide +kernel
theorem v2554 : checked 11 2554 = true := by decide +kernel
theorem v5110 : checked 12 5110 = true := by decide +kernel
theorem v10222 : checked 13 10222 = true := by decide +kernel
theorem v20446 : checked 14 20446 = true := by decide +kernel
theorem v40894 : checked 15 40894 = true := by decide +kernel
theorem v81790 : checked 16 81790 = true := by decide +kernel
theorem v163582 : checked 17 163582 = true := by decide +kernel
theorem v327166 : checked 18 327166 = true := by decide +kernel
theorem v654334 : checked 19 654334 = true := by decide +kernel
theorem v1308670 : checked 20 1308670 = true := by decide +kernel
theorem v2617342 : checked 21 2617342 = true := by decide +kernel
theorem v5234686 : checked 22 5234686 = true := by decide +kernel
theorem v10469374 : checked 23 10469374 = true := by decide +kernel
theorem v20938750 : checked 24 20938750 = true := by decide +kernel
theorem v41877502 : checked 25 41877502 = true := by decide +kernel
theorem v83755006 : checked 26 83755006 = true := by decide +kernel
theorem v167510014 : checked 27 167510014 = true := by decide +kernel
theorem v335020030 : checked 28 335020030 = true := by decide +kernel
theorem v335020031 : checked 28 335020031 = true := by decide +kernel
theorem v167510015 : checked 27 167510015 = true := join 27 167510015 (by decide +kernel) v335020030 v335020031
theorem v83755007 : checked 26 83755007 = true := join 26 83755007 (by decide +kernel) v167510014 v167510015
theorem v41877503 : checked 25 41877503 = true := join 25 41877503 (by decide +kernel) v83755006 v83755007
theorem v20938751 : checked 24 20938751 = true := join 24 20938751 (by decide +kernel) v41877502 v41877503
theorem v10469375 : checked 23 10469375 = true := join 23 10469375 (by decide +kernel) v20938750 v20938751
theorem v5234687 : checked 22 5234687 = true := join 22 5234687 (by decide +kernel) v10469374 v10469375
theorem v2617343 : checked 21 2617343 = true := join 21 2617343 (by decide +kernel) v5234686 v5234687
theorem v1308671 : checked 20 1308671 = true := join 20 1308671 (by decide +kernel) v2617342 v2617343
theorem v654335 : checked 19 654335 = true := join 19 654335 (by decide +kernel) v1308670 v1308671
theorem v327167 : checked 18 327167 = true := join 18 327167 (by decide +kernel) v654334 v654335
theorem v163583 : checked 17 163583 = true := join 17 163583 (by decide +kernel) v327166 v327167
theorem v81791 : checked 16 81791 = true := join 16 81791 (by decide +kernel) v163582 v163583
theorem v40895 : checked 15 40895 = true := join 15 40895 (by decide +kernel) v81790 v81791
theorem v20447 : checked 14 20447 = true := join 14 20447 (by decide +kernel) v40894 v40895
theorem v10223 : checked 13 10223 = true := join 13 10223 (by decide +kernel) v20446 v20447
theorem v5111 : checked 12 5111 = true := join 12 5111 (by decide +kernel) v10222 v10223
theorem v2555 : checked 11 2555 = true := join 11 2555 (by decide +kernel) v5110 v5111
theorem v1277 : checked 10 1277 = true := join 10 1277 (by decide +kernel) v2554 v2555
theorem v638 : checked 9 638 = true := join 9 638 (by decide +kernel) v1276 v1277
theorem v2556 : checked 11 2556 = true := by decide +kernel
theorem v5114 : checked 12 5114 = true := by decide +kernel
theorem v10230 : checked 13 10230 = true := by decide +kernel
theorem v20462 : checked 14 20462 = true := by decide +kernel
theorem v40926 : checked 15 40926 = true := by decide +kernel
theorem v81854 : checked 16 81854 = true := by decide +kernel
theorem v163710 : checked 17 163710 = true := by decide +kernel
theorem v327422 : checked 18 327422 = true := by decide +kernel
theorem v654846 : checked 19 654846 = true := by decide +kernel
theorem v1309694 : checked 20 1309694 = true := by decide +kernel
theorem v2619390 : checked 21 2619390 = true := by decide +kernel
theorem v5238782 : checked 22 5238782 = true := by decide +kernel
theorem v10477566 : checked 23 10477566 = true := by decide +kernel
theorem v20955134 : checked 24 20955134 = true := by decide +kernel
theorem v41910270 : checked 25 41910270 = true := by decide +kernel
theorem v83820542 : checked 26 83820542 = true := by decide +kernel
theorem v167641086 : checked 27 167641086 = true := by decide +kernel
theorem v335282174 : checked 28 335282174 = true := by decide +kernel
theorem v670564350 : checked 29 670564350 = true := by decide +kernel
theorem v1341128702 : checked 30 1341128702 = true := by decide +kernel
theorem v2682257406 : checked 31 2682257406 = true := by decide +kernel
theorem v5364514814 : checked 32 5364514814 = true := by decide +kernel
theorem v5364514815 : checked 32 5364514815 = true := by decide +kernel
theorem v2682257407 : checked 31 2682257407 = true := join 31 2682257407 (by decide +kernel) v5364514814 v5364514815
theorem v1341128703 : checked 30 1341128703 = true := join 30 1341128703 (by decide +kernel) v2682257406 v2682257407
theorem v670564351 : checked 29 670564351 = true := join 29 670564351 (by decide +kernel) v1341128702 v1341128703
theorem v335282175 : checked 28 335282175 = true := join 28 335282175 (by decide +kernel) v670564350 v670564351
theorem v167641087 : checked 27 167641087 = true := join 27 167641087 (by decide +kernel) v335282174 v335282175
theorem v83820543 : checked 26 83820543 = true := join 26 83820543 (by decide +kernel) v167641086 v167641087
theorem v41910271 : checked 25 41910271 = true := join 25 41910271 (by decide +kernel) v83820542 v83820543
theorem v20955135 : checked 24 20955135 = true := join 24 20955135 (by decide +kernel) v41910270 v41910271
theorem v10477567 : checked 23 10477567 = true := join 23 10477567 (by decide +kernel) v20955134 v20955135
theorem v5238783 : checked 22 5238783 = true := join 22 5238783 (by decide +kernel) v10477566 v10477567
theorem v2619391 : checked 21 2619391 = true := join 21 2619391 (by decide +kernel) v5238782 v5238783
theorem v1309695 : checked 20 1309695 = true := join 20 1309695 (by decide +kernel) v2619390 v2619391
theorem v654847 : checked 19 654847 = true := join 19 654847 (by decide +kernel) v1309694 v1309695
theorem v327423 : checked 18 327423 = true := join 18 327423 (by decide +kernel) v654846 v654847
theorem v163711 : checked 17 163711 = true := join 17 163711 (by decide +kernel) v327422 v327423
theorem v81855 : checked 16 81855 = true := join 16 81855 (by decide +kernel) v163710 v163711
theorem v40927 : checked 15 40927 = true := join 15 40927 (by decide +kernel) v81854 v81855
theorem v20463 : checked 14 20463 = true := join 14 20463 (by decide +kernel) v40926 v40927
theorem v10231 : checked 13 10231 = true := join 13 10231 (by decide +kernel) v20462 v20463
theorem v5115 : checked 12 5115 = true := join 12 5115 (by decide +kernel) v10230 v10231
theorem v2557 : checked 11 2557 = true := join 11 2557 (by decide +kernel) v5114 v5115
theorem v1278 : checked 10 1278 = true := join 10 1278 (by decide +kernel) v2556 v2557

end Erdos789

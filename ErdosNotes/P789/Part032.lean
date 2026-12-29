import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v212 : checked 7 212 = true := by decide +kernel
theorem v426 : checked 8 426 = true := by decide +kernel
theorem v1708 : checked 10 1708 = true := by decide +kernel
theorem v3418 : checked 11 3418 = true := by decide +kernel
theorem v6838 : checked 12 6838 = true := by decide +kernel
theorem v13678 : checked 13 13678 = true := by decide +kernel
theorem v27358 : checked 14 27358 = true := by decide +kernel
theorem v54718 : checked 15 54718 = true := by decide +kernel
theorem v109438 : checked 16 109438 = true := by decide +kernel
theorem v218878 : checked 17 218878 = true := by decide +kernel
theorem v437758 : checked 18 437758 = true := by decide +kernel
theorem v437759 : checked 18 437759 = true := by decide +kernel
theorem v218879 : checked 17 218879 = true := join 17 218879 (by decide +kernel) v437758 v437759
theorem v109439 : checked 16 109439 = true := join 16 109439 (by decide +kernel) v218878 v218879
theorem v54719 : checked 15 54719 = true := join 15 54719 (by decide +kernel) v109438 v109439
theorem v27359 : checked 14 27359 = true := join 14 27359 (by decide +kernel) v54718 v54719
theorem v13679 : checked 13 13679 = true := join 13 13679 (by decide +kernel) v27358 v27359
theorem v6839 : checked 12 6839 = true := join 12 6839 (by decide +kernel) v13678 v13679
theorem v3419 : checked 11 3419 = true := join 11 3419 (by decide +kernel) v6838 v6839
theorem v1709 : checked 10 1709 = true := join 10 1709 (by decide +kernel) v3418 v3419
theorem v854 : checked 9 854 = true := join 9 854 (by decide +kernel) v1708 v1709
theorem v1710 : checked 10 1710 = true := by decide +kernel
theorem v3422 : checked 11 3422 = true := by decide +kernel
theorem v6846 : checked 12 6846 = true := by decide +kernel
theorem v13694 : checked 13 13694 = true := by decide +kernel
theorem v27390 : checked 14 27390 = true := by decide +kernel
theorem v54782 : checked 15 54782 = true := by decide +kernel
theorem v109566 : checked 16 109566 = true := by decide +kernel
theorem v219134 : checked 17 219134 = true := by decide +kernel
theorem v438270 : checked 18 438270 = true := by decide +kernel
theorem v876542 : checked 19 876542 = true := by decide +kernel
theorem v1753086 : checked 20 1753086 = true := by decide +kernel
theorem v3506174 : checked 21 3506174 = true := by decide +kernel
theorem v7012350 : checked 22 7012350 = true := by decide +kernel
theorem v14024702 : checked 23 14024702 = true := by decide +kernel
theorem v28049406 : checked 24 28049406 = true := by decide +kernel
theorem v56098814 : checked 25 56098814 = true := by decide +kernel
theorem v112197630 : checked 26 112197630 = true := by decide +kernel
theorem v224395262 : checked 27 224395262 = true := by decide +kernel
theorem v448790526 : checked 28 448790526 = true := by decide +kernel
theorem v897581054 : checked 29 897581054 = true := by decide +kernel
theorem v1795162110 : checked 30 1795162110 = true := by decide +kernel
theorem v3590324222 : checked 31 3590324222 = true := by decide +kernel
theorem v7180648446 : checked 32 7180648446 = true := by decide +kernel
theorem v7180648447 : checked 32 7180648447 = true := by decide +kernel
theorem v3590324223 : checked 31 3590324223 = true := join 31 3590324223 (by decide +kernel) v7180648446 v7180648447
theorem v1795162111 : checked 30 1795162111 = true := join 30 1795162111 (by decide +kernel) v3590324222 v3590324223
theorem v897581055 : checked 29 897581055 = true := join 29 897581055 (by decide +kernel) v1795162110 v1795162111
theorem v448790527 : checked 28 448790527 = true := join 28 448790527 (by decide +kernel) v897581054 v897581055
theorem v224395263 : checked 27 224395263 = true := join 27 224395263 (by decide +kernel) v448790526 v448790527
theorem v112197631 : checked 26 112197631 = true := join 26 112197631 (by decide +kernel) v224395262 v224395263
theorem v56098815 : checked 25 56098815 = true := join 25 56098815 (by decide +kernel) v112197630 v112197631
theorem v28049407 : checked 24 28049407 = true := join 24 28049407 (by decide +kernel) v56098814 v56098815
theorem v14024703 : checked 23 14024703 = true := join 23 14024703 (by decide +kernel) v28049406 v28049407
theorem v7012351 : checked 22 7012351 = true := join 22 7012351 (by decide +kernel) v14024702 v14024703
theorem v3506175 : checked 21 3506175 = true := join 21 3506175 (by decide +kernel) v7012350 v7012351
theorem v1753087 : checked 20 1753087 = true := join 20 1753087 (by decide +kernel) v3506174 v3506175
theorem v876543 : checked 19 876543 = true := join 19 876543 (by decide +kernel) v1753086 v1753087
theorem v438271 : checked 18 438271 = true := join 18 438271 (by decide +kernel) v876542 v876543
theorem v219135 : checked 17 219135 = true := join 17 219135 (by decide +kernel) v438270 v438271
theorem v109567 : checked 16 109567 = true := join 16 109567 (by decide +kernel) v219134 v219135
theorem v54783 : checked 15 54783 = true := join 15 54783 (by decide +kernel) v109566 v109567
theorem v27391 : checked 14 27391 = true := join 14 27391 (by decide +kernel) v54782 v54783
theorem v13695 : checked 13 13695 = true := join 13 13695 (by decide +kernel) v27390 v27391
theorem v6847 : checked 12 6847 = true := join 12 6847 (by decide +kernel) v13694 v13695
theorem v3423 : checked 11 3423 = true := join 11 3423 (by decide +kernel) v6846 v6847
theorem v1711 : checked 10 1711 = true := join 10 1711 (by decide +kernel) v3422 v3423
theorem v855 : checked 9 855 = true := join 9 855 (by decide +kernel) v1710 v1711
theorem v427 : checked 8 427 = true := join 8 427 (by decide +kernel) v854 v855
theorem v213 : checked 7 213 = true := join 7 213 (by decide +kernel) v426 v427
theorem v106 : checked 6 106 = true := join 6 106 (by decide +kernel) v212 v213
theorem v428 : checked 8 428 = true := by decide +kernel
theorem v858 : checked 9 858 = true := by decide +kernel
theorem v1718 : checked 10 1718 = true := by decide +kernel
theorem v3438 : checked 11 3438 = true := by decide +kernel
theorem v6878 : checked 12 6878 = true := by decide +kernel
theorem v13758 : checked 13 13758 = true := by decide +kernel
theorem v27518 : checked 14 27518 = true := by decide +kernel
theorem v55038 : checked 15 55038 = true := by decide +kernel
theorem v110078 : checked 16 110078 = true := by decide +kernel
theorem v220158 : checked 17 220158 = true := by decide +kernel
theorem v440318 : checked 18 440318 = true := by decide +kernel
theorem v880638 : checked 19 880638 = true := by decide +kernel
theorem v1761278 : checked 20 1761278 = true := by decide +kernel
theorem v3522558 : checked 21 3522558 = true := by decide +kernel
theorem v7045118 : checked 22 7045118 = true := by decide +kernel
theorem v14090238 : checked 23 14090238 = true := by decide +kernel
theorem v28180478 : checked 24 28180478 = true := by decide +kernel
theorem v56360958 : checked 25 56360958 = true := by decide +kernel
theorem v112721918 : checked 26 112721918 = true := by decide +kernel
theorem v112721919 : checked 26 112721919 = true := by decide +kernel
theorem v56360959 : checked 25 56360959 = true := join 25 56360959 (by decide +kernel) v112721918 v112721919
theorem v28180479 : checked 24 28180479 = true := join 24 28180479 (by decide +kernel) v56360958 v56360959
theorem v14090239 : checked 23 14090239 = true := join 23 14090239 (by decide +kernel) v28180478 v28180479
theorem v7045119 : checked 22 7045119 = true := join 22 7045119 (by decide +kernel) v14090238 v14090239
theorem v3522559 : checked 21 3522559 = true := join 21 3522559 (by decide +kernel) v7045118 v7045119
theorem v1761279 : checked 20 1761279 = true := join 20 1761279 (by decide +kernel) v3522558 v3522559
theorem v880639 : checked 19 880639 = true := join 19 880639 (by decide +kernel) v1761278 v1761279
theorem v440319 : checked 18 440319 = true := join 18 440319 (by decide +kernel) v880638 v880639
theorem v220159 : checked 17 220159 = true := join 17 220159 (by decide +kernel) v440318 v440319
theorem v110079 : checked 16 110079 = true := join 16 110079 (by decide +kernel) v220158 v220159
theorem v55039 : checked 15 55039 = true := join 15 55039 (by decide +kernel) v110078 v110079
theorem v27519 : checked 14 27519 = true := join 14 27519 (by decide +kernel) v55038 v55039
theorem v13759 : checked 13 13759 = true := join 13 13759 (by decide +kernel) v27518 v27519
theorem v6879 : checked 12 6879 = true := join 12 6879 (by decide +kernel) v13758 v13759
theorem v3439 : checked 11 3439 = true := join 11 3439 (by decide +kernel) v6878 v6879
theorem v1719 : checked 10 1719 = true := join 10 1719 (by decide +kernel) v3438 v3439
theorem v859 : checked 9 859 = true := join 9 859 (by decide +kernel) v1718 v1719
theorem v429 : checked 8 429 = true := join 8 429 (by decide +kernel) v858 v859
theorem v214 : checked 7 214 = true := join 7 214 (by decide +kernel) v428 v429
theorem v860 : checked 9 860 = true := by decide +kernel
theorem v1722 : checked 10 1722 = true := by decide +kernel
theorem v3446 : checked 11 3446 = true := by decide +kernel
theorem v6894 : checked 12 6894 = true := by decide +kernel
theorem v13790 : checked 13 13790 = true := by decide +kernel
theorem v27582 : checked 14 27582 = true := by decide +kernel
theorem v55166 : checked 15 55166 = true := by decide +kernel
theorem v110334 : checked 16 110334 = true := by decide +kernel
theorem v220670 : checked 17 220670 = true := by decide +kernel
theorem v441342 : checked 18 441342 = true := by decide +kernel
theorem v882686 : checked 19 882686 = true := by decide +kernel
theorem v1765374 : checked 20 1765374 = true := by decide +kernel
theorem v3530750 : checked 21 3530750 = true := by decide +kernel
theorem v7061502 : checked 22 7061502 = true := by decide +kernel
theorem v7061503 : checked 22 7061503 = true := by decide +kernel
theorem v3530751 : checked 21 3530751 = true := join 21 3530751 (by decide +kernel) v7061502 v7061503
theorem v1765375 : checked 20 1765375 = true := join 20 1765375 (by decide +kernel) v3530750 v3530751
theorem v882687 : checked 19 882687 = true := join 19 882687 (by decide +kernel) v1765374 v1765375
theorem v441343 : checked 18 441343 = true := join 18 441343 (by decide +kernel) v882686 v882687
theorem v220671 : checked 17 220671 = true := join 17 220671 (by decide +kernel) v441342 v441343
theorem v110335 : checked 16 110335 = true := join 16 110335 (by decide +kernel) v220670 v220671
theorem v55167 : checked 15 55167 = true := join 15 55167 (by decide +kernel) v110334 v110335
theorem v27583 : checked 14 27583 = true := join 14 27583 (by decide +kernel) v55166 v55167
theorem v13791 : checked 13 13791 = true := join 13 13791 (by decide +kernel) v27582 v27583
theorem v6895 : checked 12 6895 = true := join 12 6895 (by decide +kernel) v13790 v13791
theorem v3447 : checked 11 3447 = true := join 11 3447 (by decide +kernel) v6894 v6895
theorem v1723 : checked 10 1723 = true := join 10 1723 (by decide +kernel) v3446 v3447
theorem v861 : checked 9 861 = true := join 9 861 (by decide +kernel) v1722 v1723
theorem v430 : checked 8 430 = true := join 8 430 (by decide +kernel) v860 v861
theorem v1724 : checked 10 1724 = true := by decide +kernel
theorem v3450 : checked 11 3450 = true := by decide +kernel
theorem v6902 : checked 12 6902 = true := by decide +kernel
theorem v13806 : checked 13 13806 = true := by decide +kernel
theorem v27614 : checked 14 27614 = true := by decide +kernel
theorem v55230 : checked 15 55230 = true := by decide +kernel
theorem v110462 : checked 16 110462 = true := by decide +kernel
theorem v220926 : checked 17 220926 = true := by decide +kernel
theorem v441854 : checked 18 441854 = true := by decide +kernel
theorem v883710 : checked 19 883710 = true := by decide +kernel
theorem v1767422 : checked 20 1767422 = true := by decide +kernel
theorem v3534846 : checked 21 3534846 = true := by decide +kernel
theorem v3534847 : checked 21 3534847 = true := by decide +kernel
theorem v1767423 : checked 20 1767423 = true := join 20 1767423 (by decide +kernel) v3534846 v3534847
theorem v883711 : checked 19 883711 = true := join 19 883711 (by decide +kernel) v1767422 v1767423
theorem v441855 : checked 18 441855 = true := join 18 441855 (by decide +kernel) v883710 v883711
theorem v220927 : checked 17 220927 = true := join 17 220927 (by decide +kernel) v441854 v441855
theorem v110463 : checked 16 110463 = true := join 16 110463 (by decide +kernel) v220926 v220927
theorem v55231 : checked 15 55231 = true := join 15 55231 (by decide +kernel) v110462 v110463
theorem v27615 : checked 14 27615 = true := join 14 27615 (by decide +kernel) v55230 v55231
theorem v13807 : checked 13 13807 = true := join 13 13807 (by decide +kernel) v27614 v27615
theorem v6903 : checked 12 6903 = true := join 12 6903 (by decide +kernel) v13806 v13807
theorem v3451 : checked 11 3451 = true := join 11 3451 (by decide +kernel) v6902 v6903
theorem v1725 : checked 10 1725 = true := join 10 1725 (by decide +kernel) v3450 v3451
theorem v862 : checked 9 862 = true := join 9 862 (by decide +kernel) v1724 v1725
theorem v3452 : checked 11 3452 = true := by decide +kernel
theorem v6906 : checked 12 6906 = true := by decide +kernel
theorem v13814 : checked 13 13814 = true := by decide +kernel
theorem v27630 : checked 14 27630 = true := by decide +kernel
theorem v55262 : checked 15 55262 = true := by decide +kernel
theorem v110526 : checked 16 110526 = true := by decide +kernel
theorem v221054 : checked 17 221054 = true := by decide +kernel
theorem v442110 : checked 18 442110 = true := by decide +kernel
theorem v884222 : checked 19 884222 = true := by decide +kernel
theorem v1768446 : checked 20 1768446 = true := by decide +kernel
theorem v3536894 : checked 21 3536894 = true := by decide +kernel
theorem v7073790 : checked 22 7073790 = true := by decide +kernel
theorem v14147582 : checked 23 14147582 = true := by decide +kernel
theorem v28295166 : checked 24 28295166 = true := by decide +kernel
theorem v56590334 : checked 25 56590334 = true := by decide +kernel
theorem v113180670 : checked 26 113180670 = true := by decide +kernel
theorem v113180671 : checked 26 113180671 = true := by decide +kernel
theorem v56590335 : checked 25 56590335 = true := join 25 56590335 (by decide +kernel) v113180670 v113180671
theorem v28295167 : checked 24 28295167 = true := join 24 28295167 (by decide +kernel) v56590334 v56590335
theorem v14147583 : checked 23 14147583 = true := join 23 14147583 (by decide +kernel) v28295166 v28295167
theorem v7073791 : checked 22 7073791 = true := join 22 7073791 (by decide +kernel) v14147582 v14147583
theorem v3536895 : checked 21 3536895 = true := join 21 3536895 (by decide +kernel) v7073790 v7073791
theorem v1768447 : checked 20 1768447 = true := join 20 1768447 (by decide +kernel) v3536894 v3536895
theorem v884223 : checked 19 884223 = true := join 19 884223 (by decide +kernel) v1768446 v1768447
theorem v442111 : checked 18 442111 = true := join 18 442111 (by decide +kernel) v884222 v884223
theorem v221055 : checked 17 221055 = true := join 17 221055 (by decide +kernel) v442110 v442111
theorem v110527 : checked 16 110527 = true := join 16 110527 (by decide +kernel) v221054 v221055
theorem v55263 : checked 15 55263 = true := join 15 55263 (by decide +kernel) v110526 v110527
theorem v27631 : checked 14 27631 = true := join 14 27631 (by decide +kernel) v55262 v55263
theorem v13815 : checked 13 13815 = true := join 13 13815 (by decide +kernel) v27630 v27631
theorem v6907 : checked 12 6907 = true := join 12 6907 (by decide +kernel) v13814 v13815
theorem v3453 : checked 11 3453 = true := join 11 3453 (by decide +kernel) v6906 v6907
theorem v1726 : checked 10 1726 = true := join 10 1726 (by decide +kernel) v3452 v3453
theorem v6908 : checked 12 6908 = true := by decide +kernel
theorem v13818 : checked 13 13818 = true := by decide +kernel
theorem v27638 : checked 14 27638 = true := by decide +kernel
theorem v55278 : checked 15 55278 = true := by decide +kernel
theorem v110558 : checked 16 110558 = true := by decide +kernel
theorem v221118 : checked 17 221118 = true := by decide +kernel
theorem v442238 : checked 18 442238 = true := by decide +kernel
theorem v884478 : checked 19 884478 = true := by decide +kernel
theorem v1768958 : checked 20 1768958 = true := by decide +kernel
theorem v3537918 : checked 21 3537918 = true := by decide +kernel
theorem v7075838 : checked 22 7075838 = true := by decide +kernel
theorem v14151678 : checked 23 14151678 = true := by decide +kernel
theorem v28303358 : checked 24 28303358 = true := by decide +kernel
theorem v56606718 : checked 25 56606718 = true := by decide +kernel
theorem v113213438 : checked 26 113213438 = true := by decide +kernel
theorem v226426878 : checked 27 226426878 = true := by decide +kernel
theorem v226426879 : checked 27 226426879 = true := by decide +kernel
theorem v113213439 : checked 26 113213439 = true := join 26 113213439 (by decide +kernel) v226426878 v226426879
theorem v56606719 : checked 25 56606719 = true := join 25 56606719 (by decide +kernel) v113213438 v113213439
theorem v28303359 : checked 24 28303359 = true := join 24 28303359 (by decide +kernel) v56606718 v56606719
theorem v14151679 : checked 23 14151679 = true := join 23 14151679 (by decide +kernel) v28303358 v28303359
theorem v7075839 : checked 22 7075839 = true := join 22 7075839 (by decide +kernel) v14151678 v14151679
theorem v3537919 : checked 21 3537919 = true := join 21 3537919 (by decide +kernel) v7075838 v7075839
theorem v1768959 : checked 20 1768959 = true := join 20 1768959 (by decide +kernel) v3537918 v3537919
theorem v884479 : checked 19 884479 = true := join 19 884479 (by decide +kernel) v1768958 v1768959
theorem v442239 : checked 18 442239 = true := join 18 442239 (by decide +kernel) v884478 v884479
theorem v221119 : checked 17 221119 = true := join 17 221119 (by decide +kernel) v442238 v442239
theorem v110559 : checked 16 110559 = true := join 16 110559 (by decide +kernel) v221118 v221119
theorem v55279 : checked 15 55279 = true := join 15 55279 (by decide +kernel) v110558 v110559
theorem v27639 : checked 14 27639 = true := join 14 27639 (by decide +kernel) v55278 v55279
theorem v13819 : checked 13 13819 = true := join 13 13819 (by decide +kernel) v27638 v27639
theorem v6909 : checked 12 6909 = true := join 12 6909 (by decide +kernel) v13818 v13819
theorem v3454 : checked 11 3454 = true := join 11 3454 (by decide +kernel) v6908 v6909

end Erdos789

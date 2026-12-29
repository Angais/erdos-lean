import ErdosNotes.P789.Middle.Core

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789.Middle

theorem v52 : checked 5 52 = true := by decide +kernel
theorem v106 : checked 6 106 = true := by decide +kernel
theorem v214 : checked 7 214 = true := by decide +kernel
theorem v430 : checked 8 430 = true := by decide +kernel
theorem v862 : checked 9 862 = true := by decide +kernel
theorem v1726 : checked 10 1726 = true := by decide +kernel
theorem v3454 : checked 11 3454 = true := by decide +kernel
theorem v6910 : checked 12 6910 = true := by decide +kernel
theorem v13822 : checked 13 13822 = true := by decide +kernel
theorem v27646 : checked 14 27646 = true := by decide +kernel
theorem v55294 : checked 15 55294 = true := by decide +kernel
theorem v110590 : checked 16 110590 = true := by decide +kernel
theorem v221182 : checked 17 221182 = true := by decide +kernel
theorem v442366 : checked 18 442366 = true := by decide +kernel
theorem v884734 : checked 19 884734 = true := by decide +kernel
theorem v1769470 : checked 20 1769470 = true := by decide +kernel
theorem v3538942 : checked 21 3538942 = true := by decide +kernel
theorem v7077886 : checked 22 7077886 = true := by decide +kernel
theorem v14155774 : checked 23 14155774 = true := by decide +kernel
theorem v28311550 : checked 24 28311550 = true := by decide +kernel
theorem v56623102 : checked 25 56623102 = true := by decide +kernel
theorem v113246206 : checked 26 113246206 = true := by decide +kernel
theorem v226492414 : checked 27 226492414 = true := by decide +kernel
theorem v452984830 : checked 28 452984830 = true := by decide +kernel
theorem v452984831 : checked 28 452984831 = true := by decide +kernel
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
theorem v1727 : checked 10 1727 = true := join 10 1727 (by decide +kernel) v3454 v3455
theorem v863 : checked 9 863 = true := join 9 863 (by decide +kernel) v1726 v1727
theorem v431 : checked 8 431 = true := join 8 431 (by decide +kernel) v862 v863
theorem v215 : checked 7 215 = true := join 7 215 (by decide +kernel) v430 v431
theorem v107 : checked 6 107 = true := join 6 107 (by decide +kernel) v214 v215
theorem v53 : checked 5 53 = true := join 5 53 (by decide +kernel) v106 v107
theorem v26 : checked 4 26 = true := join 4 26 (by decide +kernel) v52 v53
theorem v216 : checked 7 216 = true := by decide +kernel
theorem v434 : checked 8 434 = true := by decide +kernel
theorem v870 : checked 9 870 = true := by decide +kernel
theorem v871 : checked 9 871 = true := by decide +kernel
theorem v435 : checked 8 435 = true := join 8 435 (by decide +kernel) v870 v871
theorem v217 : checked 7 217 = true := join 7 217 (by decide +kernel) v434 v435
theorem v108 : checked 6 108 = true := join 6 108 (by decide +kernel) v216 v217
theorem v218 : checked 7 218 = true := by decide +kernel
theorem v438 : checked 8 438 = true := by decide +kernel
theorem v878 : checked 9 878 = true := by decide +kernel
theorem v1758 : checked 10 1758 = true := by decide +kernel
theorem v3518 : checked 11 3518 = true := by decide +kernel
theorem v7038 : checked 12 7038 = true := by decide +kernel
theorem v14078 : checked 13 14078 = true := by decide +kernel
theorem v28158 : checked 14 28158 = true := by decide +kernel
theorem v56318 : checked 15 56318 = true := by decide +kernel
theorem v112638 : checked 16 112638 = true := by decide +kernel
theorem v225278 : checked 17 225278 = true := by decide +kernel
theorem v450558 : checked 18 450558 = true := by decide +kernel
theorem v901118 : checked 19 901118 = true := by decide +kernel
theorem v1802238 : checked 20 1802238 = true := by decide +kernel
theorem v3604478 : checked 21 3604478 = true := by decide +kernel
theorem v7208958 : checked 22 7208958 = true := by decide +kernel
theorem v14417918 : checked 23 14417918 = true := by decide +kernel
theorem v28835838 : checked 24 28835838 = true := by decide +kernel
theorem v28835839 : checked 24 28835839 = true := by decide +kernel
theorem v14417919 : checked 23 14417919 = true := join 23 14417919 (by decide +kernel) v28835838 v28835839
theorem v7208959 : checked 22 7208959 = true := join 22 7208959 (by decide +kernel) v14417918 v14417919
theorem v3604479 : checked 21 3604479 = true := join 21 3604479 (by decide +kernel) v7208958 v7208959
theorem v1802239 : checked 20 1802239 = true := join 20 1802239 (by decide +kernel) v3604478 v3604479
theorem v901119 : checked 19 901119 = true := join 19 901119 (by decide +kernel) v1802238 v1802239
theorem v450559 : checked 18 450559 = true := join 18 450559 (by decide +kernel) v901118 v901119
theorem v225279 : checked 17 225279 = true := join 17 225279 (by decide +kernel) v450558 v450559
theorem v112639 : checked 16 112639 = true := join 16 112639 (by decide +kernel) v225278 v225279
theorem v56319 : checked 15 56319 = true := join 15 56319 (by decide +kernel) v112638 v112639
theorem v28159 : checked 14 28159 = true := join 14 28159 (by decide +kernel) v56318 v56319
theorem v14079 : checked 13 14079 = true := join 13 14079 (by decide +kernel) v28158 v28159
theorem v7039 : checked 12 7039 = true := join 12 7039 (by decide +kernel) v14078 v14079
theorem v3519 : checked 11 3519 = true := join 11 3519 (by decide +kernel) v7038 v7039
theorem v1759 : checked 10 1759 = true := join 10 1759 (by decide +kernel) v3518 v3519
theorem v879 : checked 9 879 = true := join 9 879 (by decide +kernel) v1758 v1759
theorem v439 : checked 8 439 = true := join 8 439 (by decide +kernel) v878 v879
theorem v219 : checked 7 219 = true := join 7 219 (by decide +kernel) v438 v439
theorem v109 : checked 6 109 = true := join 6 109 (by decide +kernel) v218 v219
theorem v54 : checked 5 54 = true := join 5 54 (by decide +kernel) v108 v109
theorem v220 : checked 7 220 = true := by decide +kernel
theorem v442 : checked 8 442 = true := by decide +kernel
theorem v886 : checked 9 886 = true := by decide +kernel
theorem v1774 : checked 10 1774 = true := by decide +kernel
theorem v3550 : checked 11 3550 = true := by decide +kernel
theorem v14204 : checked 13 14204 = true := by decide +kernel
theorem v28410 : checked 14 28410 = true := by decide +kernel
theorem v28411 : checked 14 28411 = true := by decide +kernel
theorem v14205 : checked 13 14205 = true := join 13 14205 (by decide +kernel) v28410 v28411
theorem v7102 : checked 12 7102 = true := join 12 7102 (by decide +kernel) v14204 v14205
theorem v14206 : checked 13 14206 = true := by decide +kernel
theorem v28414 : checked 14 28414 = true := by decide +kernel
theorem v56830 : checked 15 56830 = true := by decide +kernel
theorem v113662 : checked 16 113662 = true := by decide +kernel
theorem v227326 : checked 17 227326 = true := by decide +kernel
theorem v454654 : checked 18 454654 = true := by decide +kernel
theorem v909310 : checked 19 909310 = true := by decide +kernel
theorem v1818622 : checked 20 1818622 = true := by decide +kernel
theorem v3637246 : checked 21 3637246 = true := by decide +kernel
theorem v7274494 : checked 22 7274494 = true := by decide +kernel
theorem v14548990 : checked 23 14548990 = true := by decide +kernel
theorem v29097982 : checked 24 29097982 = true := by decide +kernel
theorem v58195966 : checked 25 58195966 = true := by decide +kernel
theorem v58195967 : checked 25 58195967 = true := by decide +kernel
theorem v29097983 : checked 24 29097983 = true := join 24 29097983 (by decide +kernel) v58195966 v58195967
theorem v14548991 : checked 23 14548991 = true := join 23 14548991 (by decide +kernel) v29097982 v29097983
theorem v7274495 : checked 22 7274495 = true := join 22 7274495 (by decide +kernel) v14548990 v14548991
theorem v3637247 : checked 21 3637247 = true := join 21 3637247 (by decide +kernel) v7274494 v7274495
theorem v1818623 : checked 20 1818623 = true := join 20 1818623 (by decide +kernel) v3637246 v3637247
theorem v909311 : checked 19 909311 = true := join 19 909311 (by decide +kernel) v1818622 v1818623
theorem v454655 : checked 18 454655 = true := join 18 454655 (by decide +kernel) v909310 v909311
theorem v227327 : checked 17 227327 = true := join 17 227327 (by decide +kernel) v454654 v454655
theorem v113663 : checked 16 113663 = true := join 16 113663 (by decide +kernel) v227326 v227327
theorem v56831 : checked 15 56831 = true := join 15 56831 (by decide +kernel) v113662 v113663
theorem v28415 : checked 14 28415 = true := join 14 28415 (by decide +kernel) v56830 v56831
theorem v14207 : checked 13 14207 = true := join 13 14207 (by decide +kernel) v28414 v28415
theorem v7103 : checked 12 7103 = true := join 12 7103 (by decide +kernel) v14206 v14207
theorem v3551 : checked 11 3551 = true := join 11 3551 (by decide +kernel) v7102 v7103
theorem v1775 : checked 10 1775 = true := join 10 1775 (by decide +kernel) v3550 v3551
theorem v887 : checked 9 887 = true := join 9 887 (by decide +kernel) v1774 v1775
theorem v443 : checked 8 443 = true := join 8 443 (by decide +kernel) v886 v887
theorem v221 : checked 7 221 = true := join 7 221 (by decide +kernel) v442 v443
theorem v110 : checked 6 110 = true := join 6 110 (by decide +kernel) v220 v221
theorem v444 : checked 8 444 = true := by decide +kernel
theorem v890 : checked 9 890 = true := by decide +kernel
theorem v1782 : checked 10 1782 = true := by decide +kernel
theorem v3566 : checked 11 3566 = true := by decide +kernel
theorem v7134 : checked 12 7134 = true := by decide +kernel
theorem v14270 : checked 13 14270 = true := by decide +kernel
theorem v28542 : checked 14 28542 = true := by decide +kernel
theorem v57086 : checked 15 57086 = true := by decide +kernel
theorem v114174 : checked 16 114174 = true := by decide +kernel
theorem v228350 : checked 17 228350 = true := by decide +kernel
theorem v456702 : checked 18 456702 = true := by decide +kernel
theorem v913406 : checked 19 913406 = true := by decide +kernel
theorem v1826814 : checked 20 1826814 = true := by decide +kernel
theorem v3653630 : checked 21 3653630 = true := by decide +kernel
theorem v7307262 : checked 22 7307262 = true := by decide +kernel
theorem v14614526 : checked 23 14614526 = true := by decide +kernel
theorem v29229054 : checked 24 29229054 = true := by decide +kernel
theorem v58458110 : checked 25 58458110 = true := by decide +kernel
theorem v58458111 : checked 25 58458111 = true := by decide +kernel
theorem v29229055 : checked 24 29229055 = true := join 24 29229055 (by decide +kernel) v58458110 v58458111
theorem v14614527 : checked 23 14614527 = true := join 23 14614527 (by decide +kernel) v29229054 v29229055
theorem v7307263 : checked 22 7307263 = true := join 22 7307263 (by decide +kernel) v14614526 v14614527
theorem v3653631 : checked 21 3653631 = true := join 21 3653631 (by decide +kernel) v7307262 v7307263
theorem v1826815 : checked 20 1826815 = true := join 20 1826815 (by decide +kernel) v3653630 v3653631
theorem v913407 : checked 19 913407 = true := join 19 913407 (by decide +kernel) v1826814 v1826815
theorem v456703 : checked 18 456703 = true := join 18 456703 (by decide +kernel) v913406 v913407
theorem v228351 : checked 17 228351 = true := join 17 228351 (by decide +kernel) v456702 v456703
theorem v114175 : checked 16 114175 = true := join 16 114175 (by decide +kernel) v228350 v228351
theorem v57087 : checked 15 57087 = true := join 15 57087 (by decide +kernel) v114174 v114175
theorem v28543 : checked 14 28543 = true := join 14 28543 (by decide +kernel) v57086 v57087
theorem v14271 : checked 13 14271 = true := join 13 14271 (by decide +kernel) v28542 v28543
theorem v7135 : checked 12 7135 = true := join 12 7135 (by decide +kernel) v14270 v14271
theorem v3567 : checked 11 3567 = true := join 11 3567 (by decide +kernel) v7134 v7135
theorem v1783 : checked 10 1783 = true := join 10 1783 (by decide +kernel) v3566 v3567
theorem v891 : checked 9 891 = true := join 9 891 (by decide +kernel) v1782 v1783
theorem v445 : checked 8 445 = true := join 8 445 (by decide +kernel) v890 v891
theorem v222 : checked 7 222 = true := join 7 222 (by decide +kernel) v444 v445
theorem v892 : checked 9 892 = true := by decide +kernel
theorem v1786 : checked 10 1786 = true := by decide +kernel
theorem v3574 : checked 11 3574 = true := by decide +kernel
theorem v7150 : checked 12 7150 = true := by decide +kernel
theorem v14302 : checked 13 14302 = true := by decide +kernel
theorem v28606 : checked 14 28606 = true := by decide +kernel
theorem v57214 : checked 15 57214 = true := by decide +kernel
theorem v114430 : checked 16 114430 = true := by decide +kernel
theorem v228862 : checked 17 228862 = true := by decide +kernel
theorem v457726 : checked 18 457726 = true := by decide +kernel
theorem v915454 : checked 19 915454 = true := by decide +kernel
theorem v1830910 : checked 20 1830910 = true := by decide +kernel
theorem v3661822 : checked 21 3661822 = true := by decide +kernel
theorem v7323646 : checked 22 7323646 = true := by decide +kernel
theorem v14647294 : checked 23 14647294 = true := by decide +kernel
theorem v29294590 : checked 24 29294590 = true := by decide +kernel
theorem v29294591 : checked 24 29294591 = true := by decide +kernel
theorem v14647295 : checked 23 14647295 = true := join 23 14647295 (by decide +kernel) v29294590 v29294591
theorem v7323647 : checked 22 7323647 = true := join 22 7323647 (by decide +kernel) v14647294 v14647295
theorem v3661823 : checked 21 3661823 = true := join 21 3661823 (by decide +kernel) v7323646 v7323647
theorem v1830911 : checked 20 1830911 = true := join 20 1830911 (by decide +kernel) v3661822 v3661823
theorem v915455 : checked 19 915455 = true := join 19 915455 (by decide +kernel) v1830910 v1830911
theorem v457727 : checked 18 457727 = true := join 18 457727 (by decide +kernel) v915454 v915455
theorem v228863 : checked 17 228863 = true := join 17 228863 (by decide +kernel) v457726 v457727
theorem v114431 : checked 16 114431 = true := join 16 114431 (by decide +kernel) v228862 v228863
theorem v57215 : checked 15 57215 = true := join 15 57215 (by decide +kernel) v114430 v114431
theorem v28607 : checked 14 28607 = true := join 14 28607 (by decide +kernel) v57214 v57215
theorem v14303 : checked 13 14303 = true := join 13 14303 (by decide +kernel) v28606 v28607
theorem v7151 : checked 12 7151 = true := join 12 7151 (by decide +kernel) v14302 v14303
theorem v3575 : checked 11 3575 = true := join 11 3575 (by decide +kernel) v7150 v7151
theorem v1787 : checked 10 1787 = true := join 10 1787 (by decide +kernel) v3574 v3575
theorem v893 : checked 9 893 = true := join 9 893 (by decide +kernel) v1786 v1787
theorem v446 : checked 8 446 = true := join 8 446 (by decide +kernel) v892 v893
theorem v1788 : checked 10 1788 = true := by decide +kernel
theorem v3578 : checked 11 3578 = true := by decide +kernel
theorem v7158 : checked 12 7158 = true := by decide +kernel
theorem v14318 : checked 13 14318 = true := by decide +kernel
theorem v28638 : checked 14 28638 = true := by decide +kernel
theorem v57278 : checked 15 57278 = true := by decide +kernel
theorem v114558 : checked 16 114558 = true := by decide +kernel
theorem v229118 : checked 17 229118 = true := by decide +kernel
theorem v458238 : checked 18 458238 = true := by decide +kernel
theorem v916478 : checked 19 916478 = true := by decide +kernel
theorem v1832958 : checked 20 1832958 = true := by decide +kernel
theorem v3665918 : checked 21 3665918 = true := by decide +kernel
theorem v7331838 : checked 22 7331838 = true := by decide +kernel
theorem v14663678 : checked 23 14663678 = true := by decide +kernel
theorem v29327358 : checked 24 29327358 = true := by decide +kernel
theorem v29327359 : checked 24 29327359 = true := by decide +kernel
theorem v14663679 : checked 23 14663679 = true := join 23 14663679 (by decide +kernel) v29327358 v29327359
theorem v7331839 : checked 22 7331839 = true := join 22 7331839 (by decide +kernel) v14663678 v14663679
theorem v3665919 : checked 21 3665919 = true := join 21 3665919 (by decide +kernel) v7331838 v7331839
theorem v1832959 : checked 20 1832959 = true := join 20 1832959 (by decide +kernel) v3665918 v3665919
theorem v916479 : checked 19 916479 = true := join 19 916479 (by decide +kernel) v1832958 v1832959
theorem v458239 : checked 18 458239 = true := join 18 458239 (by decide +kernel) v916478 v916479
theorem v229119 : checked 17 229119 = true := join 17 229119 (by decide +kernel) v458238 v458239
theorem v114559 : checked 16 114559 = true := join 16 114559 (by decide +kernel) v229118 v229119
theorem v57279 : checked 15 57279 = true := join 15 57279 (by decide +kernel) v114558 v114559
theorem v28639 : checked 14 28639 = true := join 14 28639 (by decide +kernel) v57278 v57279
theorem v14319 : checked 13 14319 = true := join 13 14319 (by decide +kernel) v28638 v28639
theorem v7159 : checked 12 7159 = true := join 12 7159 (by decide +kernel) v14318 v14319
theorem v3579 : checked 11 3579 = true := join 11 3579 (by decide +kernel) v7158 v7159
theorem v1789 : checked 10 1789 = true := join 10 1789 (by decide +kernel) v3578 v3579
theorem v894 : checked 9 894 = true := join 9 894 (by decide +kernel) v1788 v1789
theorem v3580 : checked 11 3580 = true := by decide +kernel
theorem v7162 : checked 12 7162 = true := by decide +kernel
theorem v14326 : checked 13 14326 = true := by decide +kernel
theorem v28654 : checked 14 28654 = true := by decide +kernel
theorem v57310 : checked 15 57310 = true := by decide +kernel
theorem v114622 : checked 16 114622 = true := by decide +kernel
theorem v229246 : checked 17 229246 = true := by decide +kernel
theorem v458494 : checked 18 458494 = true := by decide +kernel
theorem v916990 : checked 19 916990 = true := by decide +kernel
theorem v1833982 : checked 20 1833982 = true := by decide +kernel
theorem v3667966 : checked 21 3667966 = true := by decide +kernel
theorem v7335934 : checked 22 7335934 = true := by decide +kernel
theorem v14671870 : checked 23 14671870 = true := by decide +kernel
theorem v14671871 : checked 23 14671871 = true := by decide +kernel
theorem v7335935 : checked 22 7335935 = true := join 22 7335935 (by decide +kernel) v14671870 v14671871
theorem v3667967 : checked 21 3667967 = true := join 21 3667967 (by decide +kernel) v7335934 v7335935
theorem v1833983 : checked 20 1833983 = true := join 20 1833983 (by decide +kernel) v3667966 v3667967
theorem v916991 : checked 19 916991 = true := join 19 916991 (by decide +kernel) v1833982 v1833983
theorem v458495 : checked 18 458495 = true := join 18 458495 (by decide +kernel) v916990 v916991
theorem v229247 : checked 17 229247 = true := join 17 229247 (by decide +kernel) v458494 v458495
theorem v114623 : checked 16 114623 = true := join 16 114623 (by decide +kernel) v229246 v229247
theorem v57311 : checked 15 57311 = true := join 15 57311 (by decide +kernel) v114622 v114623
theorem v28655 : checked 14 28655 = true := join 14 28655 (by decide +kernel) v57310 v57311
theorem v14327 : checked 13 14327 = true := join 13 14327 (by decide +kernel) v28654 v28655
theorem v7163 : checked 12 7163 = true := join 12 7163 (by decide +kernel) v14326 v14327
theorem v3581 : checked 11 3581 = true := join 11 3581 (by decide +kernel) v7162 v7163
theorem v1790 : checked 10 1790 = true := join 10 1790 (by decide +kernel) v3580 v3581

end Erdos789.Middle

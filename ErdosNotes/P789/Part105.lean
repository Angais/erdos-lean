import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v130556 : checked 16 130556 = true := by decide +kernel
theorem v522228 : checked 18 522228 = true := by decide +kernel
theorem v1044458 : checked 19 1044458 = true := by decide +kernel
theorem v2088918 : checked 20 2088918 = true := by decide +kernel
theorem v4177838 : checked 21 4177838 = true := by decide +kernel
theorem v4177839 : checked 21 4177839 = true := by decide +kernel
theorem v2088919 : checked 20 2088919 = true := join 20 2088919 (by decide +kernel) v4177838 v4177839
theorem v1044459 : checked 19 1044459 = true := join 19 1044459 (by decide +kernel) v2088918 v2088919
theorem v522229 : checked 18 522229 = true := join 18 522229 (by decide +kernel) v1044458 v1044459
theorem v261114 : checked 17 261114 = true := join 17 261114 (by decide +kernel) v522228 v522229
theorem v522230 : checked 18 522230 = true := by decide +kernel
theorem v1044462 : checked 19 1044462 = true := by decide +kernel
theorem v2088926 : checked 20 2088926 = true := by decide +kernel
theorem v4177854 : checked 21 4177854 = true := by decide +kernel
theorem v8355710 : checked 22 8355710 = true := by decide +kernel
theorem v16711422 : checked 23 16711422 = true := by decide +kernel
theorem v33422846 : checked 24 33422846 = true := by decide +kernel
theorem v66845694 : checked 25 66845694 = true := by decide +kernel
theorem v133691390 : checked 26 133691390 = true := by decide +kernel
theorem v267382782 : checked 27 267382782 = true := by decide +kernel
theorem v534765566 : checked 28 534765566 = true := by decide +kernel
theorem v1069531134 : checked 29 1069531134 = true := by decide +kernel
theorem v2139062270 : checked 30 2139062270 = true := by decide +kernel
theorem v4278124542 : checked 31 4278124542 = true := by decide +kernel
theorem v8556249086 : checked 32 8556249086 = true := by decide +kernel
theorem v17112498174 : checked 33 17112498174 = true := by decide +kernel
theorem v34224996350 : checked 34 34224996350 = true := by decide +kernel
theorem v68449992702 : checked 35 68449992702 = true := by decide +kernel
theorem v136899985406 : checked 36 136899985406 = true := by decide +kernel
theorem v273799970814 : checked 37 273799970814 = true := by decide +kernel
theorem v547599941630 : checked 38 547599941630 = true := by decide +kernel
theorem v1095199883262 : checked 39 1095199883262 = true := by decide +kernel
theorem v2190399766526 : checked 40 2190399766526 = true := by decide +kernel
theorem v4380799533054 : checked 41 4380799533054 = true := by decide +kernel
theorem v8761599066110 : checked 42 8761599066110 = true := by decide +kernel
theorem v17523198132222 : checked 43 17523198132222 = true := by decide +kernel
theorem v17523198132223 : checked 43 17523198132223 = true := by decide +kernel
theorem v8761599066111 : checked 42 8761599066111 = true := join 42 8761599066111 (by decide +kernel) v17523198132222 v17523198132223
theorem v4380799533055 : checked 41 4380799533055 = true := join 41 4380799533055 (by decide +kernel) v8761599066110 v8761599066111
theorem v2190399766527 : checked 40 2190399766527 = true := join 40 2190399766527 (by decide +kernel) v4380799533054 v4380799533055
theorem v1095199883263 : checked 39 1095199883263 = true := join 39 1095199883263 (by decide +kernel) v2190399766526 v2190399766527
theorem v547599941631 : checked 38 547599941631 = true := join 38 547599941631 (by decide +kernel) v1095199883262 v1095199883263
theorem v273799970815 : checked 37 273799970815 = true := join 37 273799970815 (by decide +kernel) v547599941630 v547599941631
theorem v136899985407 : checked 36 136899985407 = true := join 36 136899985407 (by decide +kernel) v273799970814 v273799970815
theorem v68449992703 : checked 35 68449992703 = true := join 35 68449992703 (by decide +kernel) v136899985406 v136899985407
theorem v34224996351 : checked 34 34224996351 = true := join 34 34224996351 (by decide +kernel) v68449992702 v68449992703
theorem v17112498175 : checked 33 17112498175 = true := join 33 17112498175 (by decide +kernel) v34224996350 v34224996351
theorem v8556249087 : checked 32 8556249087 = true := join 32 8556249087 (by decide +kernel) v17112498174 v17112498175
theorem v4278124543 : checked 31 4278124543 = true := join 31 4278124543 (by decide +kernel) v8556249086 v8556249087
theorem v2139062271 : checked 30 2139062271 = true := join 30 2139062271 (by decide +kernel) v4278124542 v4278124543
theorem v1069531135 : checked 29 1069531135 = true := join 29 1069531135 (by decide +kernel) v2139062270 v2139062271
theorem v534765567 : checked 28 534765567 = true := join 28 534765567 (by decide +kernel) v1069531134 v1069531135
theorem v267382783 : checked 27 267382783 = true := join 27 267382783 (by decide +kernel) v534765566 v534765567
theorem v133691391 : checked 26 133691391 = true := join 26 133691391 (by decide +kernel) v267382782 v267382783
theorem v66845695 : checked 25 66845695 = true := join 25 66845695 (by decide +kernel) v133691390 v133691391
theorem v33422847 : checked 24 33422847 = true := join 24 33422847 (by decide +kernel) v66845694 v66845695
theorem v16711423 : checked 23 16711423 = true := join 23 16711423 (by decide +kernel) v33422846 v33422847
theorem v8355711 : checked 22 8355711 = true := join 22 8355711 (by decide +kernel) v16711422 v16711423
theorem v4177855 : checked 21 4177855 = true := join 21 4177855 (by decide +kernel) v8355710 v8355711
theorem v2088927 : checked 20 2088927 = true := join 20 2088927 (by decide +kernel) v4177854 v4177855
theorem v1044463 : checked 19 1044463 = true := join 19 1044463 (by decide +kernel) v2088926 v2088927
theorem v522231 : checked 18 522231 = true := join 18 522231 (by decide +kernel) v1044462 v1044463
theorem v261115 : checked 17 261115 = true := join 17 261115 (by decide +kernel) v522230 v522231
theorem v130557 : checked 16 130557 = true := join 16 130557 (by decide +kernel) v261114 v261115
theorem v65278 : checked 15 65278 = true := join 15 65278 (by decide +kernel) v130556 v130557
theorem v522232 : checked 18 522232 = true := by decide +kernel
theorem v1044466 : checked 19 1044466 = true := by decide +kernel
theorem v1044467 : checked 19 1044467 = true := by decide +kernel
theorem v522233 : checked 18 522233 = true := join 18 522233 (by decide +kernel) v1044466 v1044467
theorem v261116 : checked 17 261116 = true := join 17 261116 (by decide +kernel) v522232 v522233
theorem v522234 : checked 18 522234 = true := by decide +kernel
theorem v1044470 : checked 19 1044470 = true := by decide +kernel
theorem v2088942 : checked 20 2088942 = true := by decide +kernel
theorem v4177886 : checked 21 4177886 = true := by decide +kernel
theorem v8355774 : checked 22 8355774 = true := by decide +kernel
theorem v16711550 : checked 23 16711550 = true := by decide +kernel
theorem v33423102 : checked 24 33423102 = true := by decide +kernel
theorem v66846206 : checked 25 66846206 = true := by decide +kernel
theorem v133692414 : checked 26 133692414 = true := by decide +kernel
theorem v267384830 : checked 27 267384830 = true := by decide +kernel
theorem v534769662 : checked 28 534769662 = true := by decide +kernel
theorem v1069539326 : checked 29 1069539326 = true := by decide +kernel
theorem v2139078654 : checked 30 2139078654 = true := by decide +kernel
theorem v4278157310 : checked 31 4278157310 = true := by decide +kernel
theorem v8556314622 : checked 32 8556314622 = true := by decide +kernel
theorem v17112629246 : checked 33 17112629246 = true := by decide +kernel
theorem v34225258494 : checked 34 34225258494 = true := by decide +kernel
theorem v68450516990 : checked 35 68450516990 = true := by decide +kernel
theorem v136901033982 : checked 36 136901033982 = true := by decide +kernel
theorem v273802067966 : checked 37 273802067966 = true := by decide +kernel
theorem v547604135934 : checked 38 547604135934 = true := by decide +kernel
theorem v1095208271870 : checked 39 1095208271870 = true := by decide +kernel
theorem v2190416543742 : checked 40 2190416543742 = true := by decide +kernel
theorem v4380833087486 : checked 41 4380833087486 = true := by decide +kernel
theorem v4380833087487 : checked 41 4380833087487 = true := by decide +kernel
theorem v2190416543743 : checked 40 2190416543743 = true := join 40 2190416543743 (by decide +kernel) v4380833087486 v4380833087487
theorem v1095208271871 : checked 39 1095208271871 = true := join 39 1095208271871 (by decide +kernel) v2190416543742 v2190416543743
theorem v547604135935 : checked 38 547604135935 = true := join 38 547604135935 (by decide +kernel) v1095208271870 v1095208271871
theorem v273802067967 : checked 37 273802067967 = true := join 37 273802067967 (by decide +kernel) v547604135934 v547604135935
theorem v136901033983 : checked 36 136901033983 = true := join 36 136901033983 (by decide +kernel) v273802067966 v273802067967
theorem v68450516991 : checked 35 68450516991 = true := join 35 68450516991 (by decide +kernel) v136901033982 v136901033983
theorem v34225258495 : checked 34 34225258495 = true := join 34 34225258495 (by decide +kernel) v68450516990 v68450516991
theorem v17112629247 : checked 33 17112629247 = true := join 33 17112629247 (by decide +kernel) v34225258494 v34225258495
theorem v8556314623 : checked 32 8556314623 = true := join 32 8556314623 (by decide +kernel) v17112629246 v17112629247
theorem v4278157311 : checked 31 4278157311 = true := join 31 4278157311 (by decide +kernel) v8556314622 v8556314623
theorem v2139078655 : checked 30 2139078655 = true := join 30 2139078655 (by decide +kernel) v4278157310 v4278157311
theorem v1069539327 : checked 29 1069539327 = true := join 29 1069539327 (by decide +kernel) v2139078654 v2139078655
theorem v534769663 : checked 28 534769663 = true := join 28 534769663 (by decide +kernel) v1069539326 v1069539327
theorem v267384831 : checked 27 267384831 = true := join 27 267384831 (by decide +kernel) v534769662 v534769663
theorem v133692415 : checked 26 133692415 = true := join 26 133692415 (by decide +kernel) v267384830 v267384831
theorem v66846207 : checked 25 66846207 = true := join 25 66846207 (by decide +kernel) v133692414 v133692415
theorem v33423103 : checked 24 33423103 = true := join 24 33423103 (by decide +kernel) v66846206 v66846207
theorem v16711551 : checked 23 16711551 = true := join 23 16711551 (by decide +kernel) v33423102 v33423103
theorem v8355775 : checked 22 8355775 = true := join 22 8355775 (by decide +kernel) v16711550 v16711551
theorem v4177887 : checked 21 4177887 = true := join 21 4177887 (by decide +kernel) v8355774 v8355775
theorem v2088943 : checked 20 2088943 = true := join 20 2088943 (by decide +kernel) v4177886 v4177887
theorem v1044471 : checked 19 1044471 = true := join 19 1044471 (by decide +kernel) v2088942 v2088943
theorem v522235 : checked 18 522235 = true := join 18 522235 (by decide +kernel) v1044470 v1044471
theorem v261117 : checked 17 261117 = true := join 17 261117 (by decide +kernel) v522234 v522235
theorem v130558 : checked 16 130558 = true := join 16 130558 (by decide +kernel) v261116 v261117
theorem v1044472 : checked 19 1044472 = true := by decide +kernel
theorem v1044473 : checked 19 1044473 = true := by decide +kernel
theorem v522236 : checked 18 522236 = true := join 18 522236 (by decide +kernel) v1044472 v1044473
theorem v2088948 : checked 20 2088948 = true := by decide +kernel
theorem v4177898 : checked 21 4177898 = true := by decide +kernel
theorem v8355798 : checked 22 8355798 = true := by decide +kernel
theorem v16711598 : checked 23 16711598 = true := by decide +kernel
theorem v33423198 : checked 24 33423198 = true := by decide +kernel
theorem v33423199 : checked 24 33423199 = true := by decide +kernel
theorem v16711599 : checked 23 16711599 = true := join 23 16711599 (by decide +kernel) v33423198 v33423199
theorem v8355799 : checked 22 8355799 = true := join 22 8355799 (by decide +kernel) v16711598 v16711599
theorem v4177899 : checked 21 4177899 = true := join 21 4177899 (by decide +kernel) v8355798 v8355799
theorem v2088949 : checked 20 2088949 = true := join 20 2088949 (by decide +kernel) v4177898 v4177899
theorem v1044474 : checked 19 1044474 = true := join 19 1044474 (by decide +kernel) v2088948 v2088949
theorem v4177900 : checked 21 4177900 = true := by decide +kernel
theorem v4177901 : checked 21 4177901 = true := by decide +kernel
theorem v2088950 : checked 20 2088950 = true := join 20 2088950 (by decide +kernel) v4177900 v4177901
theorem v8355804 : checked 22 8355804 = true := by decide +kernel
theorem v16711610 : checked 23 16711610 = true := by decide +kernel
theorem v33423222 : checked 24 33423222 = true := by decide +kernel
theorem v66846446 : checked 25 66846446 = true := by decide +kernel
theorem v133692894 : checked 26 133692894 = true := by decide +kernel
theorem v133692895 : checked 26 133692895 = true := by decide +kernel
theorem v66846447 : checked 25 66846447 = true := join 25 66846447 (by decide +kernel) v133692894 v133692895
theorem v33423223 : checked 24 33423223 = true := join 24 33423223 (by decide +kernel) v66846446 v66846447
theorem v16711611 : checked 23 16711611 = true := join 23 16711611 (by decide +kernel) v33423222 v33423223
theorem v8355805 : checked 22 8355805 = true := join 22 8355805 (by decide +kernel) v16711610 v16711611
theorem v4177902 : checked 21 4177902 = true := join 21 4177902 (by decide +kernel) v8355804 v8355805
theorem v8355806 : checked 22 8355806 = true := by decide +kernel
theorem v33423228 : checked 24 33423228 = true := by decide +kernel
theorem v33423229 : checked 24 33423229 = true := by decide +kernel
theorem v16711614 : checked 23 16711614 = true := join 23 16711614 (by decide +kernel) v33423228 v33423229
theorem v33423230 : checked 24 33423230 = true := by decide +kernel
theorem v66846462 : checked 25 66846462 = true := by decide +kernel
theorem v133692926 : checked 26 133692926 = true := by decide +kernel
theorem v267385854 : checked 27 267385854 = true := by decide +kernel
theorem v1069543420 : checked 29 1069543420 = true := by decide +kernel
theorem v2139086842 : checked 30 2139086842 = true := by decide +kernel
theorem v2139086843 : checked 30 2139086843 = true := by decide +kernel
theorem v1069543421 : checked 29 1069543421 = true := join 29 1069543421 (by decide +kernel) v2139086842 v2139086843
theorem v534771710 : checked 28 534771710 = true := join 28 534771710 (by decide +kernel) v1069543420 v1069543421
theorem v1069543422 : checked 29 1069543422 = true := by decide +kernel
theorem v2139086846 : checked 30 2139086846 = true := by decide +kernel
theorem v4278173694 : checked 31 4278173694 = true := by decide +kernel
theorem v8556347390 : checked 32 8556347390 = true := by decide +kernel
theorem v17112694782 : checked 33 17112694782 = true := by decide +kernel
theorem v34225389566 : checked 34 34225389566 = true := by decide +kernel
theorem v68450779134 : checked 35 68450779134 = true := by decide +kernel
theorem v136901558270 : checked 36 136901558270 = true := by decide +kernel
theorem v273803116542 : checked 37 273803116542 = true := by decide +kernel
theorem v547606233086 : checked 38 547606233086 = true := by decide +kernel
theorem v1095212466174 : checked 39 1095212466174 = true := by decide +kernel
theorem v2190424932350 : checked 40 2190424932350 = true := by decide +kernel
theorem v4380849864702 : checked 41 4380849864702 = true := by decide +kernel
theorem v8761699729406 : checked 42 8761699729406 = true := by decide +kernel
theorem v17523399458814 : checked 43 17523399458814 = true := by decide +kernel
theorem v35046798917630 : checked 44 35046798917630 = true := by decide +kernel
theorem v70093597835262 : checked 45 70093597835262 = true := by decide +kernel
theorem v140187195670526 : checked 46 140187195670526 = true := by decide +kernel
theorem v280374391341054 : checked 47 280374391341054 = true := by decide +kernel
theorem v560748782682110 : checked 48 560748782682110 = true := by decide +kernel
theorem v1121497565364222 : checked 49 1121497565364222 = true := by decide +kernel
theorem v1121497565364223 : checked 49 1121497565364223 = true := by decide +kernel
theorem v560748782682111 : checked 48 560748782682111 = true := join 48 560748782682111 (by decide +kernel) v1121497565364222 v1121497565364223
theorem v280374391341055 : checked 47 280374391341055 = true := join 47 280374391341055 (by decide +kernel) v560748782682110 v560748782682111
theorem v140187195670527 : checked 46 140187195670527 = true := join 46 140187195670527 (by decide +kernel) v280374391341054 v280374391341055
theorem v70093597835263 : checked 45 70093597835263 = true := join 45 70093597835263 (by decide +kernel) v140187195670526 v140187195670527
theorem v35046798917631 : checked 44 35046798917631 = true := join 44 35046798917631 (by decide +kernel) v70093597835262 v70093597835263
theorem v17523399458815 : checked 43 17523399458815 = true := join 43 17523399458815 (by decide +kernel) v35046798917630 v35046798917631
theorem v8761699729407 : checked 42 8761699729407 = true := join 42 8761699729407 (by decide +kernel) v17523399458814 v17523399458815
theorem v4380849864703 : checked 41 4380849864703 = true := join 41 4380849864703 (by decide +kernel) v8761699729406 v8761699729407
theorem v2190424932351 : checked 40 2190424932351 = true := join 40 2190424932351 (by decide +kernel) v4380849864702 v4380849864703
theorem v1095212466175 : checked 39 1095212466175 = true := join 39 1095212466175 (by decide +kernel) v2190424932350 v2190424932351
theorem v547606233087 : checked 38 547606233087 = true := join 38 547606233087 (by decide +kernel) v1095212466174 v1095212466175
theorem v273803116543 : checked 37 273803116543 = true := join 37 273803116543 (by decide +kernel) v547606233086 v547606233087
theorem v136901558271 : checked 36 136901558271 = true := join 36 136901558271 (by decide +kernel) v273803116542 v273803116543
theorem v68450779135 : checked 35 68450779135 = true := join 35 68450779135 (by decide +kernel) v136901558270 v136901558271
theorem v34225389567 : checked 34 34225389567 = true := join 34 34225389567 (by decide +kernel) v68450779134 v68450779135
theorem v17112694783 : checked 33 17112694783 = true := join 33 17112694783 (by decide +kernel) v34225389566 v34225389567
theorem v8556347391 : checked 32 8556347391 = true := join 32 8556347391 (by decide +kernel) v17112694782 v17112694783
theorem v4278173695 : checked 31 4278173695 = true := join 31 4278173695 (by decide +kernel) v8556347390 v8556347391
theorem v2139086847 : checked 30 2139086847 = true := join 30 2139086847 (by decide +kernel) v4278173694 v4278173695
theorem v1069543423 : checked 29 1069543423 = true := join 29 1069543423 (by decide +kernel) v2139086846 v2139086847
theorem v534771711 : checked 28 534771711 = true := join 28 534771711 (by decide +kernel) v1069543422 v1069543423
theorem v267385855 : checked 27 267385855 = true := join 27 267385855 (by decide +kernel) v534771710 v534771711
theorem v133692927 : checked 26 133692927 = true := join 26 133692927 (by decide +kernel) v267385854 v267385855
theorem v66846463 : checked 25 66846463 = true := join 25 66846463 (by decide +kernel) v133692926 v133692927
theorem v33423231 : checked 24 33423231 = true := join 24 33423231 (by decide +kernel) v66846462 v66846463
theorem v16711615 : checked 23 16711615 = true := join 23 16711615 (by decide +kernel) v33423230 v33423231
theorem v8355807 : checked 22 8355807 = true := join 22 8355807 (by decide +kernel) v16711614 v16711615
theorem v4177903 : checked 21 4177903 = true := join 21 4177903 (by decide +kernel) v8355806 v8355807
theorem v2088951 : checked 20 2088951 = true := join 20 2088951 (by decide +kernel) v4177902 v4177903
theorem v1044475 : checked 19 1044475 = true := join 19 1044475 (by decide +kernel) v2088950 v2088951
theorem v522237 : checked 18 522237 = true := join 18 522237 (by decide +kernel) v1044474 v1044475
theorem v261118 : checked 17 261118 = true := join 17 261118 (by decide +kernel) v522236 v522237

end Erdos789

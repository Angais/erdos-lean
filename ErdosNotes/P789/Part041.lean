import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v14328 : checked 13 14328 = true := by decide +kernel
theorem v28658 : checked 14 28658 = true := by decide +kernel
theorem v57318 : checked 15 57318 = true := by decide +kernel
theorem v114638 : checked 16 114638 = true := by decide +kernel
theorem v229278 : checked 17 229278 = true := by decide +kernel
theorem v458558 : checked 18 458558 = true := by decide +kernel
theorem v917118 : checked 19 917118 = true := by decide +kernel
theorem v1834238 : checked 20 1834238 = true := by decide +kernel
theorem v3668478 : checked 21 3668478 = true := by decide +kernel
theorem v7336958 : checked 22 7336958 = true := by decide +kernel
theorem v14673918 : checked 23 14673918 = true := by decide +kernel
theorem v29347838 : checked 24 29347838 = true := by decide +kernel
theorem v29347839 : checked 24 29347839 = true := by decide +kernel
theorem v14673919 : checked 23 14673919 = true := join 23 14673919 (by decide +kernel) v29347838 v29347839
theorem v7336959 : checked 22 7336959 = true := join 22 7336959 (by decide +kernel) v14673918 v14673919
theorem v3668479 : checked 21 3668479 = true := join 21 3668479 (by decide +kernel) v7336958 v7336959
theorem v1834239 : checked 20 1834239 = true := join 20 1834239 (by decide +kernel) v3668478 v3668479
theorem v917119 : checked 19 917119 = true := join 19 917119 (by decide +kernel) v1834238 v1834239
theorem v458559 : checked 18 458559 = true := join 18 458559 (by decide +kernel) v917118 v917119
theorem v229279 : checked 17 229279 = true := join 17 229279 (by decide +kernel) v458558 v458559
theorem v114639 : checked 16 114639 = true := join 16 114639 (by decide +kernel) v229278 v229279
theorem v57319 : checked 15 57319 = true := join 15 57319 (by decide +kernel) v114638 v114639
theorem v28659 : checked 14 28659 = true := join 14 28659 (by decide +kernel) v57318 v57319
theorem v14329 : checked 13 14329 = true := join 13 14329 (by decide +kernel) v28658 v28659
theorem v7164 : checked 12 7164 = true := join 12 7164 (by decide +kernel) v14328 v14329
theorem v28660 : checked 14 28660 = true := by decide +kernel
theorem v57322 : checked 15 57322 = true := by decide +kernel
theorem v114646 : checked 16 114646 = true := by decide +kernel
theorem v229294 : checked 17 229294 = true := by decide +kernel
theorem v458590 : checked 18 458590 = true := by decide +kernel
theorem v917182 : checked 19 917182 = true := by decide +kernel
theorem v1834366 : checked 20 1834366 = true := by decide +kernel
theorem v3668734 : checked 21 3668734 = true := by decide +kernel
theorem v7337470 : checked 22 7337470 = true := by decide +kernel
theorem v14674942 : checked 23 14674942 = true := by decide +kernel
theorem v29349886 : checked 24 29349886 = true := by decide +kernel
theorem v58699774 : checked 25 58699774 = true := by decide +kernel
theorem v58699775 : checked 25 58699775 = true := by decide +kernel
theorem v29349887 : checked 24 29349887 = true := join 24 29349887 (by decide +kernel) v58699774 v58699775
theorem v14674943 : checked 23 14674943 = true := join 23 14674943 (by decide +kernel) v29349886 v29349887
theorem v7337471 : checked 22 7337471 = true := join 22 7337471 (by decide +kernel) v14674942 v14674943
theorem v3668735 : checked 21 3668735 = true := join 21 3668735 (by decide +kernel) v7337470 v7337471
theorem v1834367 : checked 20 1834367 = true := join 20 1834367 (by decide +kernel) v3668734 v3668735
theorem v917183 : checked 19 917183 = true := join 19 917183 (by decide +kernel) v1834366 v1834367
theorem v458591 : checked 18 458591 = true := join 18 458591 (by decide +kernel) v917182 v917183
theorem v229295 : checked 17 229295 = true := join 17 229295 (by decide +kernel) v458590 v458591
theorem v114647 : checked 16 114647 = true := join 16 114647 (by decide +kernel) v229294 v229295
theorem v57323 : checked 15 57323 = true := join 15 57323 (by decide +kernel) v114646 v114647
theorem v28661 : checked 14 28661 = true := join 14 28661 (by decide +kernel) v57322 v57323
theorem v14330 : checked 13 14330 = true := join 13 14330 (by decide +kernel) v28660 v28661
theorem v57324 : checked 15 57324 = true := by decide +kernel
theorem v114650 : checked 16 114650 = true := by decide +kernel
theorem v229302 : checked 17 229302 = true := by decide +kernel
theorem v458606 : checked 18 458606 = true := by decide +kernel
theorem v917214 : checked 19 917214 = true := by decide +kernel
theorem v1834430 : checked 20 1834430 = true := by decide +kernel
theorem v3668862 : checked 21 3668862 = true := by decide +kernel
theorem v7337726 : checked 22 7337726 = true := by decide +kernel
theorem v14675454 : checked 23 14675454 = true := by decide +kernel
theorem v29350910 : checked 24 29350910 = true := by decide +kernel
theorem v58701822 : checked 25 58701822 = true := by decide +kernel
theorem v58701823 : checked 25 58701823 = true := by decide +kernel
theorem v29350911 : checked 24 29350911 = true := join 24 29350911 (by decide +kernel) v58701822 v58701823
theorem v14675455 : checked 23 14675455 = true := join 23 14675455 (by decide +kernel) v29350910 v29350911
theorem v7337727 : checked 22 7337727 = true := join 22 7337727 (by decide +kernel) v14675454 v14675455
theorem v3668863 : checked 21 3668863 = true := join 21 3668863 (by decide +kernel) v7337726 v7337727
theorem v1834431 : checked 20 1834431 = true := join 20 1834431 (by decide +kernel) v3668862 v3668863
theorem v917215 : checked 19 917215 = true := join 19 917215 (by decide +kernel) v1834430 v1834431
theorem v458607 : checked 18 458607 = true := join 18 458607 (by decide +kernel) v917214 v917215
theorem v229303 : checked 17 229303 = true := join 17 229303 (by decide +kernel) v458606 v458607
theorem v114651 : checked 16 114651 = true := join 16 114651 (by decide +kernel) v229302 v229303
theorem v57325 : checked 15 57325 = true := join 15 57325 (by decide +kernel) v114650 v114651
theorem v28662 : checked 14 28662 = true := join 14 28662 (by decide +kernel) v57324 v57325
theorem v114652 : checked 16 114652 = true := by decide +kernel
theorem v229306 : checked 17 229306 = true := by decide +kernel
theorem v458614 : checked 18 458614 = true := by decide +kernel
theorem v917230 : checked 19 917230 = true := by decide +kernel
theorem v1834462 : checked 20 1834462 = true := by decide +kernel
theorem v3668926 : checked 21 3668926 = true := by decide +kernel
theorem v7337854 : checked 22 7337854 = true := by decide +kernel
theorem v7337855 : checked 22 7337855 = true := by decide +kernel
theorem v3668927 : checked 21 3668927 = true := join 21 3668927 (by decide +kernel) v7337854 v7337855
theorem v1834463 : checked 20 1834463 = true := join 20 1834463 (by decide +kernel) v3668926 v3668927
theorem v917231 : checked 19 917231 = true := join 19 917231 (by decide +kernel) v1834462 v1834463
theorem v458615 : checked 18 458615 = true := join 18 458615 (by decide +kernel) v917230 v917231
theorem v229307 : checked 17 229307 = true := join 17 229307 (by decide +kernel) v458614 v458615
theorem v114653 : checked 16 114653 = true := join 16 114653 (by decide +kernel) v229306 v229307
theorem v57326 : checked 15 57326 = true := join 15 57326 (by decide +kernel) v114652 v114653
theorem v229308 : checked 17 229308 = true := by decide +kernel
theorem v458618 : checked 18 458618 = true := by decide +kernel
theorem v917238 : checked 19 917238 = true := by decide +kernel
theorem v1834478 : checked 20 1834478 = true := by decide +kernel
theorem v3668958 : checked 21 3668958 = true := by decide +kernel
theorem v7337918 : checked 22 7337918 = true := by decide +kernel
theorem v7337919 : checked 22 7337919 = true := by decide +kernel
theorem v3668959 : checked 21 3668959 = true := join 21 3668959 (by decide +kernel) v7337918 v7337919
theorem v1834479 : checked 20 1834479 = true := join 20 1834479 (by decide +kernel) v3668958 v3668959
theorem v917239 : checked 19 917239 = true := join 19 917239 (by decide +kernel) v1834478 v1834479
theorem v458619 : checked 18 458619 = true := join 18 458619 (by decide +kernel) v917238 v917239
theorem v229309 : checked 17 229309 = true := join 17 229309 (by decide +kernel) v458618 v458619
theorem v114654 : checked 16 114654 = true := join 16 114654 (by decide +kernel) v229308 v229309
theorem v458620 : checked 18 458620 = true := by decide +kernel
theorem v917242 : checked 19 917242 = true := by decide +kernel
theorem v1834486 : checked 20 1834486 = true := by decide +kernel
theorem v3668974 : checked 21 3668974 = true := by decide +kernel
theorem v7337950 : checked 22 7337950 = true := by decide +kernel
theorem v14675902 : checked 23 14675902 = true := by decide +kernel
theorem v29351806 : checked 24 29351806 = true := by decide +kernel
theorem v58703614 : checked 25 58703614 = true := by decide +kernel
theorem v58703615 : checked 25 58703615 = true := by decide +kernel
theorem v29351807 : checked 24 29351807 = true := join 24 29351807 (by decide +kernel) v58703614 v58703615
theorem v14675903 : checked 23 14675903 = true := join 23 14675903 (by decide +kernel) v29351806 v29351807
theorem v7337951 : checked 22 7337951 = true := join 22 7337951 (by decide +kernel) v14675902 v14675903
theorem v3668975 : checked 21 3668975 = true := join 21 3668975 (by decide +kernel) v7337950 v7337951
theorem v1834487 : checked 20 1834487 = true := join 20 1834487 (by decide +kernel) v3668974 v3668975
theorem v917243 : checked 19 917243 = true := join 19 917243 (by decide +kernel) v1834486 v1834487
theorem v458621 : checked 18 458621 = true := join 18 458621 (by decide +kernel) v917242 v917243
theorem v229310 : checked 17 229310 = true := join 17 229310 (by decide +kernel) v458620 v458621
theorem v917244 : checked 19 917244 = true := by decide +kernel
theorem v917245 : checked 19 917245 = true := by decide +kernel
theorem v458622 : checked 18 458622 = true := join 18 458622 (by decide +kernel) v917244 v917245
theorem v1834492 : checked 20 1834492 = true := by decide +kernel
theorem v3668986 : checked 21 3668986 = true := by decide +kernel
theorem v7337974 : checked 22 7337974 = true := by decide +kernel
theorem v14675950 : checked 23 14675950 = true := by decide +kernel
theorem v29351902 : checked 24 29351902 = true := by decide +kernel
theorem v29351903 : checked 24 29351903 = true := by decide +kernel
theorem v14675951 : checked 23 14675951 = true := join 23 14675951 (by decide +kernel) v29351902 v29351903
theorem v7337975 : checked 22 7337975 = true := join 22 7337975 (by decide +kernel) v14675950 v14675951
theorem v3668987 : checked 21 3668987 = true := join 21 3668987 (by decide +kernel) v7337974 v7337975
theorem v1834493 : checked 20 1834493 = true := join 20 1834493 (by decide +kernel) v3668986 v3668987
theorem v917246 : checked 19 917246 = true := join 19 917246 (by decide +kernel) v1834492 v1834493
theorem v3668988 : checked 21 3668988 = true := by decide +kernel
theorem v7337978 : checked 22 7337978 = true := by decide +kernel
theorem v14675958 : checked 23 14675958 = true := by decide +kernel
theorem v29351918 : checked 24 29351918 = true := by decide +kernel
theorem v58703838 : checked 25 58703838 = true := by decide +kernel
theorem v58703839 : checked 25 58703839 = true := by decide +kernel
theorem v29351919 : checked 24 29351919 = true := join 24 29351919 (by decide +kernel) v58703838 v58703839
theorem v14675959 : checked 23 14675959 = true := join 23 14675959 (by decide +kernel) v29351918 v29351919
theorem v7337979 : checked 22 7337979 = true := join 22 7337979 (by decide +kernel) v14675958 v14675959
theorem v3668989 : checked 21 3668989 = true := join 21 3668989 (by decide +kernel) v7337978 v7337979
theorem v1834494 : checked 20 1834494 = true := join 20 1834494 (by decide +kernel) v3668988 v3668989
theorem v7337980 : checked 22 7337980 = true := by decide +kernel
theorem v7337981 : checked 22 7337981 = true := by decide +kernel
theorem v3668990 : checked 21 3668990 = true := join 21 3668990 (by decide +kernel) v7337980 v7337981
theorem v14675964 : checked 23 14675964 = true := by decide +kernel
theorem v29351930 : checked 24 29351930 = true := by decide +kernel
theorem v58703862 : checked 25 58703862 = true := by decide +kernel
theorem v117407726 : checked 26 117407726 = true := by decide +kernel
theorem v234815454 : checked 27 234815454 = true := by decide +kernel
theorem v469630910 : checked 28 469630910 = true := by decide +kernel
theorem v939261822 : checked 29 939261822 = true := by decide +kernel
theorem v1878523646 : checked 30 1878523646 = true := by decide +kernel
theorem v3757047294 : checked 31 3757047294 = true := by decide +kernel
theorem v7514094590 : checked 32 7514094590 = true := by decide +kernel
theorem v7514094591 : checked 32 7514094591 = true := by decide +kernel
theorem v3757047295 : checked 31 3757047295 = true := join 31 3757047295 (by decide +kernel) v7514094590 v7514094591
theorem v1878523647 : checked 30 1878523647 = true := join 30 1878523647 (by decide +kernel) v3757047294 v3757047295
theorem v939261823 : checked 29 939261823 = true := join 29 939261823 (by decide +kernel) v1878523646 v1878523647
theorem v469630911 : checked 28 469630911 = true := join 28 469630911 (by decide +kernel) v939261822 v939261823
theorem v234815455 : checked 27 234815455 = true := join 27 234815455 (by decide +kernel) v469630910 v469630911
theorem v117407727 : checked 26 117407727 = true := join 26 117407727 (by decide +kernel) v234815454 v234815455
theorem v58703863 : checked 25 58703863 = true := join 25 58703863 (by decide +kernel) v117407726 v117407727
theorem v29351931 : checked 24 29351931 = true := join 24 29351931 (by decide +kernel) v58703862 v58703863
theorem v14675965 : checked 23 14675965 = true := join 23 14675965 (by decide +kernel) v29351930 v29351931
theorem v7337982 : checked 22 7337982 = true := join 22 7337982 (by decide +kernel) v14675964 v14675965
theorem v14675966 : checked 23 14675966 = true := by decide +kernel
theorem v29351934 : checked 24 29351934 = true := by decide +kernel
theorem v117407740 : checked 26 117407740 = true := by decide +kernel
theorem v117407741 : checked 26 117407741 = true := by decide +kernel
theorem v58703870 : checked 25 58703870 = true := join 25 58703870 (by decide +kernel) v117407740 v117407741
theorem v117407742 : checked 26 117407742 = true := by decide +kernel
theorem v234815486 : checked 27 234815486 = true := by decide +kernel
theorem v469630974 : checked 28 469630974 = true := by decide +kernel
theorem v939261950 : checked 29 939261950 = true := by decide +kernel
theorem v1878523902 : checked 30 1878523902 = true := by decide +kernel
theorem v3757047806 : checked 31 3757047806 = true := by decide +kernel
theorem v7514095614 : checked 32 7514095614 = true := by decide +kernel
theorem v15028191230 : checked 33 15028191230 = true := by decide +kernel
theorem v30056382462 : checked 34 30056382462 = true := by decide +kernel
theorem v60112764926 : checked 35 60112764926 = true := by decide +kernel
theorem v120225529854 : checked 36 120225529854 = true := by decide +kernel
theorem v240451059710 : checked 37 240451059710 = true := by decide +kernel
theorem v480902119422 : checked 38 480902119422 = true := by decide +kernel
theorem v961804238846 : checked 39 961804238846 = true := by decide +kernel
theorem v1923608477694 : checked 40 1923608477694 = true := by decide +kernel
theorem v3847216955390 : checked 41 3847216955390 = true := by decide +kernel
theorem v7694433910782 : checked 42 7694433910782 = true := by decide +kernel
theorem v15388867821566 : checked 43 15388867821566 = true := by decide +kernel
theorem v30777735643134 : checked 44 30777735643134 = true := by decide +kernel
theorem v61555471286270 : checked 45 61555471286270 = true := by decide +kernel
theorem v123110942572542 : checked 46 123110942572542 = true := by decide +kernel
theorem v246221885145086 : checked 47 246221885145086 = true := by decide +kernel
theorem v246221885145087 : checked 47 246221885145087 = true := by decide +kernel
theorem v123110942572543 : checked 46 123110942572543 = true := join 46 123110942572543 (by decide +kernel) v246221885145086 v246221885145087
theorem v61555471286271 : checked 45 61555471286271 = true := join 45 61555471286271 (by decide +kernel) v123110942572542 v123110942572543
theorem v30777735643135 : checked 44 30777735643135 = true := join 44 30777735643135 (by decide +kernel) v61555471286270 v61555471286271
theorem v15388867821567 : checked 43 15388867821567 = true := join 43 15388867821567 (by decide +kernel) v30777735643134 v30777735643135
theorem v7694433910783 : checked 42 7694433910783 = true := join 42 7694433910783 (by decide +kernel) v15388867821566 v15388867821567
theorem v3847216955391 : checked 41 3847216955391 = true := join 41 3847216955391 (by decide +kernel) v7694433910782 v7694433910783
theorem v1923608477695 : checked 40 1923608477695 = true := join 40 1923608477695 (by decide +kernel) v3847216955390 v3847216955391
theorem v961804238847 : checked 39 961804238847 = true := join 39 961804238847 (by decide +kernel) v1923608477694 v1923608477695
theorem v480902119423 : checked 38 480902119423 = true := join 38 480902119423 (by decide +kernel) v961804238846 v961804238847
theorem v240451059711 : checked 37 240451059711 = true := join 37 240451059711 (by decide +kernel) v480902119422 v480902119423
theorem v120225529855 : checked 36 120225529855 = true := join 36 120225529855 (by decide +kernel) v240451059710 v240451059711
theorem v60112764927 : checked 35 60112764927 = true := join 35 60112764927 (by decide +kernel) v120225529854 v120225529855
theorem v30056382463 : checked 34 30056382463 = true := join 34 30056382463 (by decide +kernel) v60112764926 v60112764927
theorem v15028191231 : checked 33 15028191231 = true := join 33 15028191231 (by decide +kernel) v30056382462 v30056382463
theorem v7514095615 : checked 32 7514095615 = true := join 32 7514095615 (by decide +kernel) v15028191230 v15028191231
theorem v3757047807 : checked 31 3757047807 = true := join 31 3757047807 (by decide +kernel) v7514095614 v7514095615
theorem v1878523903 : checked 30 1878523903 = true := join 30 1878523903 (by decide +kernel) v3757047806 v3757047807
theorem v939261951 : checked 29 939261951 = true := join 29 939261951 (by decide +kernel) v1878523902 v1878523903
theorem v469630975 : checked 28 469630975 = true := join 28 469630975 (by decide +kernel) v939261950 v939261951
theorem v234815487 : checked 27 234815487 = true := join 27 234815487 (by decide +kernel) v469630974 v469630975
theorem v117407743 : checked 26 117407743 = true := join 26 117407743 (by decide +kernel) v234815486 v234815487
theorem v58703871 : checked 25 58703871 = true := join 25 58703871 (by decide +kernel) v117407742 v117407743
theorem v29351935 : checked 24 29351935 = true := join 24 29351935 (by decide +kernel) v58703870 v58703871
theorem v14675967 : checked 23 14675967 = true := join 23 14675967 (by decide +kernel) v29351934 v29351935
theorem v7337983 : checked 22 7337983 = true := join 22 7337983 (by decide +kernel) v14675966 v14675967
theorem v3668991 : checked 21 3668991 = true := join 21 3668991 (by decide +kernel) v7337982 v7337983
theorem v1834495 : checked 20 1834495 = true := join 20 1834495 (by decide +kernel) v3668990 v3668991
theorem v917247 : checked 19 917247 = true := join 19 917247 (by decide +kernel) v1834494 v1834495
theorem v458623 : checked 18 458623 = true := join 18 458623 (by decide +kernel) v917246 v917247
theorem v229311 : checked 17 229311 = true := join 17 229311 (by decide +kernel) v458622 v458623
theorem v114655 : checked 16 114655 = true := join 16 114655 (by decide +kernel) v229310 v229311
theorem v57327 : checked 15 57327 = true := join 15 57327 (by decide +kernel) v114654 v114655
theorem v28663 : checked 14 28663 = true := join 14 28663 (by decide +kernel) v57326 v57327
theorem v14331 : checked 13 14331 = true := join 13 14331 (by decide +kernel) v28662 v28663
theorem v7165 : checked 12 7165 = true := join 12 7165 (by decide +kernel) v14330 v14331
theorem v3582 : checked 11 3582 = true := join 11 3582 (by decide +kernel) v7164 v7165

end Erdos789

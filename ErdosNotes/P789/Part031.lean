import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v13308 : checked 13 13308 = true := by decide +kernel
theorem v26618 : checked 14 26618 = true := by decide +kernel
theorem v53238 : checked 15 53238 = true := by decide +kernel
theorem v106478 : checked 16 106478 = true := by decide +kernel
theorem v212958 : checked 17 212958 = true := by decide +kernel
theorem v425918 : checked 18 425918 = true := by decide +kernel
theorem v851838 : checked 19 851838 = true := by decide +kernel
theorem v1703678 : checked 20 1703678 = true := by decide +kernel
theorem v3407358 : checked 21 3407358 = true := by decide +kernel
theorem v6814718 : checked 22 6814718 = true := by decide +kernel
theorem v13629438 : checked 23 13629438 = true := by decide +kernel
theorem v27258878 : checked 24 27258878 = true := by decide +kernel
theorem v27258879 : checked 24 27258879 = true := by decide +kernel
theorem v13629439 : checked 23 13629439 = true := join 23 13629439 (by decide +kernel) v27258878 v27258879
theorem v6814719 : checked 22 6814719 = true := join 22 6814719 (by decide +kernel) v13629438 v13629439
theorem v3407359 : checked 21 3407359 = true := join 21 3407359 (by decide +kernel) v6814718 v6814719
theorem v1703679 : checked 20 1703679 = true := join 20 1703679 (by decide +kernel) v3407358 v3407359
theorem v851839 : checked 19 851839 = true := join 19 851839 (by decide +kernel) v1703678 v1703679
theorem v425919 : checked 18 425919 = true := join 18 425919 (by decide +kernel) v851838 v851839
theorem v212959 : checked 17 212959 = true := join 17 212959 (by decide +kernel) v425918 v425919
theorem v106479 : checked 16 106479 = true := join 16 106479 (by decide +kernel) v212958 v212959
theorem v53239 : checked 15 53239 = true := join 15 53239 (by decide +kernel) v106478 v106479
theorem v26619 : checked 14 26619 = true := join 14 26619 (by decide +kernel) v53238 v53239
theorem v13309 : checked 13 13309 = true := join 13 13309 (by decide +kernel) v26618 v26619
theorem v6654 : checked 12 6654 = true := join 12 6654 (by decide +kernel) v13308 v13309
theorem v26620 : checked 14 26620 = true := by decide +kernel
theorem v53242 : checked 15 53242 = true := by decide +kernel
theorem v106486 : checked 16 106486 = true := by decide +kernel
theorem v212974 : checked 17 212974 = true := by decide +kernel
theorem v425950 : checked 18 425950 = true := by decide +kernel
theorem v851902 : checked 19 851902 = true := by decide +kernel
theorem v1703806 : checked 20 1703806 = true := by decide +kernel
theorem v3407614 : checked 21 3407614 = true := by decide +kernel
theorem v6815230 : checked 22 6815230 = true := by decide +kernel
theorem v13630462 : checked 23 13630462 = true := by decide +kernel
theorem v27260926 : checked 24 27260926 = true := by decide +kernel
theorem v54521854 : checked 25 54521854 = true := by decide +kernel
theorem v109043710 : checked 26 109043710 = true := by decide +kernel
theorem v218087422 : checked 27 218087422 = true := by decide +kernel
theorem v436174846 : checked 28 436174846 = true := by decide +kernel
theorem v872349694 : checked 29 872349694 = true := by decide +kernel
theorem v1744699390 : checked 30 1744699390 = true := by decide +kernel
theorem v1744699391 : checked 30 1744699391 = true := by decide +kernel
theorem v872349695 : checked 29 872349695 = true := join 29 872349695 (by decide +kernel) v1744699390 v1744699391
theorem v436174847 : checked 28 436174847 = true := join 28 436174847 (by decide +kernel) v872349694 v872349695
theorem v218087423 : checked 27 218087423 = true := join 27 218087423 (by decide +kernel) v436174846 v436174847
theorem v109043711 : checked 26 109043711 = true := join 26 109043711 (by decide +kernel) v218087422 v218087423
theorem v54521855 : checked 25 54521855 = true := join 25 54521855 (by decide +kernel) v109043710 v109043711
theorem v27260927 : checked 24 27260927 = true := join 24 27260927 (by decide +kernel) v54521854 v54521855
theorem v13630463 : checked 23 13630463 = true := join 23 13630463 (by decide +kernel) v27260926 v27260927
theorem v6815231 : checked 22 6815231 = true := join 22 6815231 (by decide +kernel) v13630462 v13630463
theorem v3407615 : checked 21 3407615 = true := join 21 3407615 (by decide +kernel) v6815230 v6815231
theorem v1703807 : checked 20 1703807 = true := join 20 1703807 (by decide +kernel) v3407614 v3407615
theorem v851903 : checked 19 851903 = true := join 19 851903 (by decide +kernel) v1703806 v1703807
theorem v425951 : checked 18 425951 = true := join 18 425951 (by decide +kernel) v851902 v851903
theorem v212975 : checked 17 212975 = true := join 17 212975 (by decide +kernel) v425950 v425951
theorem v106487 : checked 16 106487 = true := join 16 106487 (by decide +kernel) v212974 v212975
theorem v53243 : checked 15 53243 = true := join 15 53243 (by decide +kernel) v106486 v106487
theorem v26621 : checked 14 26621 = true := join 14 26621 (by decide +kernel) v53242 v53243
theorem v13310 : checked 13 13310 = true := join 13 13310 (by decide +kernel) v26620 v26621
theorem v53244 : checked 15 53244 = true := by decide +kernel
theorem v106490 : checked 16 106490 = true := by decide +kernel
theorem v212982 : checked 17 212982 = true := by decide +kernel
theorem v425966 : checked 18 425966 = true := by decide +kernel
theorem v851934 : checked 19 851934 = true := by decide +kernel
theorem v1703870 : checked 20 1703870 = true := by decide +kernel
theorem v3407742 : checked 21 3407742 = true := by decide +kernel
theorem v6815486 : checked 22 6815486 = true := by decide +kernel
theorem v13630974 : checked 23 13630974 = true := by decide +kernel
theorem v27261950 : checked 24 27261950 = true := by decide +kernel
theorem v54523902 : checked 25 54523902 = true := by decide +kernel
theorem v109047806 : checked 26 109047806 = true := by decide +kernel
theorem v109047807 : checked 26 109047807 = true := by decide +kernel
theorem v54523903 : checked 25 54523903 = true := join 25 54523903 (by decide +kernel) v109047806 v109047807
theorem v27261951 : checked 24 27261951 = true := join 24 27261951 (by decide +kernel) v54523902 v54523903
theorem v13630975 : checked 23 13630975 = true := join 23 13630975 (by decide +kernel) v27261950 v27261951
theorem v6815487 : checked 22 6815487 = true := join 22 6815487 (by decide +kernel) v13630974 v13630975
theorem v3407743 : checked 21 3407743 = true := join 21 3407743 (by decide +kernel) v6815486 v6815487
theorem v1703871 : checked 20 1703871 = true := join 20 1703871 (by decide +kernel) v3407742 v3407743
theorem v851935 : checked 19 851935 = true := join 19 851935 (by decide +kernel) v1703870 v1703871
theorem v425967 : checked 18 425967 = true := join 18 425967 (by decide +kernel) v851934 v851935
theorem v212983 : checked 17 212983 = true := join 17 212983 (by decide +kernel) v425966 v425967
theorem v106491 : checked 16 106491 = true := join 16 106491 (by decide +kernel) v212982 v212983
theorem v53245 : checked 15 53245 = true := join 15 53245 (by decide +kernel) v106490 v106491
theorem v26622 : checked 14 26622 = true := join 14 26622 (by decide +kernel) v53244 v53245
theorem v106492 : checked 16 106492 = true := by decide +kernel
theorem v212986 : checked 17 212986 = true := by decide +kernel
theorem v425974 : checked 18 425974 = true := by decide +kernel
theorem v851950 : checked 19 851950 = true := by decide +kernel
theorem v1703902 : checked 20 1703902 = true := by decide +kernel
theorem v3407806 : checked 21 3407806 = true := by decide +kernel
theorem v6815614 : checked 22 6815614 = true := by decide +kernel
theorem v13631230 : checked 23 13631230 = true := by decide +kernel
theorem v13631231 : checked 23 13631231 = true := by decide +kernel
theorem v6815615 : checked 22 6815615 = true := join 22 6815615 (by decide +kernel) v13631230 v13631231
theorem v3407807 : checked 21 3407807 = true := join 21 3407807 (by decide +kernel) v6815614 v6815615
theorem v1703903 : checked 20 1703903 = true := join 20 1703903 (by decide +kernel) v3407806 v3407807
theorem v851951 : checked 19 851951 = true := join 19 851951 (by decide +kernel) v1703902 v1703903
theorem v425975 : checked 18 425975 = true := join 18 425975 (by decide +kernel) v851950 v851951
theorem v212987 : checked 17 212987 = true := join 17 212987 (by decide +kernel) v425974 v425975
theorem v106493 : checked 16 106493 = true := join 16 106493 (by decide +kernel) v212986 v212987
theorem v53246 : checked 15 53246 = true := join 15 53246 (by decide +kernel) v106492 v106493
theorem v212988 : checked 17 212988 = true := by decide +kernel
theorem v425978 : checked 18 425978 = true := by decide +kernel
theorem v851958 : checked 19 851958 = true := by decide +kernel
theorem v1703918 : checked 20 1703918 = true := by decide +kernel
theorem v3407838 : checked 21 3407838 = true := by decide +kernel
theorem v6815678 : checked 22 6815678 = true := by decide +kernel
theorem v13631358 : checked 23 13631358 = true := by decide +kernel
theorem v27262718 : checked 24 27262718 = true := by decide +kernel
theorem v27262719 : checked 24 27262719 = true := by decide +kernel
theorem v13631359 : checked 23 13631359 = true := join 23 13631359 (by decide +kernel) v27262718 v27262719
theorem v6815679 : checked 22 6815679 = true := join 22 6815679 (by decide +kernel) v13631358 v13631359
theorem v3407839 : checked 21 3407839 = true := join 21 3407839 (by decide +kernel) v6815678 v6815679
theorem v1703919 : checked 20 1703919 = true := join 20 1703919 (by decide +kernel) v3407838 v3407839
theorem v851959 : checked 19 851959 = true := join 19 851959 (by decide +kernel) v1703918 v1703919
theorem v425979 : checked 18 425979 = true := join 18 425979 (by decide +kernel) v851958 v851959
theorem v212989 : checked 17 212989 = true := join 17 212989 (by decide +kernel) v425978 v425979
theorem v106494 : checked 16 106494 = true := join 16 106494 (by decide +kernel) v212988 v212989
theorem v425980 : checked 18 425980 = true := by decide +kernel
theorem v851962 : checked 19 851962 = true := by decide +kernel
theorem v1703926 : checked 20 1703926 = true := by decide +kernel
theorem v3407854 : checked 21 3407854 = true := by decide +kernel
theorem v6815710 : checked 22 6815710 = true := by decide +kernel
theorem v13631422 : checked 23 13631422 = true := by decide +kernel
theorem v27262846 : checked 24 27262846 = true := by decide +kernel
theorem v54525694 : checked 25 54525694 = true := by decide +kernel
theorem v54525695 : checked 25 54525695 = true := by decide +kernel
theorem v27262847 : checked 24 27262847 = true := join 24 27262847 (by decide +kernel) v54525694 v54525695
theorem v13631423 : checked 23 13631423 = true := join 23 13631423 (by decide +kernel) v27262846 v27262847
theorem v6815711 : checked 22 6815711 = true := join 22 6815711 (by decide +kernel) v13631422 v13631423
theorem v3407855 : checked 21 3407855 = true := join 21 3407855 (by decide +kernel) v6815710 v6815711
theorem v1703927 : checked 20 1703927 = true := join 20 1703927 (by decide +kernel) v3407854 v3407855
theorem v851963 : checked 19 851963 = true := join 19 851963 (by decide +kernel) v1703926 v1703927
theorem v425981 : checked 18 425981 = true := join 18 425981 (by decide +kernel) v851962 v851963
theorem v212990 : checked 17 212990 = true := join 17 212990 (by decide +kernel) v425980 v425981
theorem v851964 : checked 19 851964 = true := by decide +kernel
theorem v1703930 : checked 20 1703930 = true := by decide +kernel
theorem v3407862 : checked 21 3407862 = true := by decide +kernel
theorem v3407863 : checked 21 3407863 = true := by decide +kernel
theorem v1703931 : checked 20 1703931 = true := join 20 1703931 (by decide +kernel) v3407862 v3407863
theorem v851965 : checked 19 851965 = true := join 19 851965 (by decide +kernel) v1703930 v1703931
theorem v425982 : checked 18 425982 = true := join 18 425982 (by decide +kernel) v851964 v851965
theorem v1703932 : checked 20 1703932 = true := by decide +kernel
theorem v3407866 : checked 21 3407866 = true := by decide +kernel
theorem v6815734 : checked 22 6815734 = true := by decide +kernel
theorem v13631470 : checked 23 13631470 = true := by decide +kernel
theorem v13631471 : checked 23 13631471 = true := by decide +kernel
theorem v6815735 : checked 22 6815735 = true := join 22 6815735 (by decide +kernel) v13631470 v13631471
theorem v3407867 : checked 21 3407867 = true := join 21 3407867 (by decide +kernel) v6815734 v6815735
theorem v1703933 : checked 20 1703933 = true := join 20 1703933 (by decide +kernel) v3407866 v3407867
theorem v851966 : checked 19 851966 = true := join 19 851966 (by decide +kernel) v1703932 v1703933
theorem v3407868 : checked 21 3407868 = true := by decide +kernel
theorem v6815738 : checked 22 6815738 = true := by decide +kernel
theorem v13631478 : checked 23 13631478 = true := by decide +kernel
theorem v27262958 : checked 24 27262958 = true := by decide +kernel
theorem v27262959 : checked 24 27262959 = true := by decide +kernel
theorem v13631479 : checked 23 13631479 = true := join 23 13631479 (by decide +kernel) v27262958 v27262959
theorem v6815739 : checked 22 6815739 = true := join 22 6815739 (by decide +kernel) v13631478 v13631479
theorem v3407869 : checked 21 3407869 = true := join 21 3407869 (by decide +kernel) v6815738 v6815739
theorem v1703934 : checked 20 1703934 = true := join 20 1703934 (by decide +kernel) v3407868 v3407869
theorem v3407870 : checked 21 3407870 = true := by decide +kernel
theorem v13631484 : checked 23 13631484 = true := by decide +kernel
theorem v27262970 : checked 24 27262970 = true := by decide +kernel
theorem v54525942 : checked 25 54525942 = true := by decide +kernel
theorem v54525943 : checked 25 54525943 = true := by decide +kernel
theorem v27262971 : checked 24 27262971 = true := join 24 27262971 (by decide +kernel) v54525942 v54525943
theorem v13631485 : checked 23 13631485 = true := join 23 13631485 (by decide +kernel) v27262970 v27262971
theorem v6815742 : checked 22 6815742 = true := join 22 6815742 (by decide +kernel) v13631484 v13631485
theorem v27262972 : checked 24 27262972 = true := by decide +kernel
theorem v54525946 : checked 25 54525946 = true := by decide +kernel
theorem v54525947 : checked 25 54525947 = true := by decide +kernel
theorem v27262973 : checked 24 27262973 = true := join 24 27262973 (by decide +kernel) v54525946 v54525947
theorem v13631486 : checked 23 13631486 = true := join 23 13631486 (by decide +kernel) v27262972 v27262973
theorem v27262974 : checked 24 27262974 = true := by decide +kernel
theorem v109051900 : checked 26 109051900 = true := by decide +kernel
theorem v109051901 : checked 26 109051901 = true := by decide +kernel
theorem v54525950 : checked 25 54525950 = true := join 25 54525950 (by decide +kernel) v109051900 v109051901
theorem v109051902 : checked 26 109051902 = true := by decide +kernel
theorem v218103806 : checked 27 218103806 = true := by decide +kernel
theorem v436207614 : checked 28 436207614 = true := by decide +kernel
theorem v872415230 : checked 29 872415230 = true := by decide +kernel
theorem v1744830462 : checked 30 1744830462 = true := by decide +kernel
theorem v3489660926 : checked 31 3489660926 = true := by decide +kernel
theorem v6979321854 : checked 32 6979321854 = true := by decide +kernel
theorem v13958643710 : checked 33 13958643710 = true := by decide +kernel
theorem v27917287422 : checked 34 27917287422 = true := by decide +kernel
theorem v55834574846 : checked 35 55834574846 = true := by decide +kernel
theorem v111669149694 : checked 36 111669149694 = true := by decide +kernel
theorem v223338299390 : checked 37 223338299390 = true := by decide +kernel
theorem v446676598782 : checked 38 446676598782 = true := by decide +kernel
theorem v893353197566 : checked 39 893353197566 = true := by decide +kernel
theorem v1786706395134 : checked 40 1786706395134 = true := by decide +kernel
theorem v3573412790270 : checked 41 3573412790270 = true := by decide +kernel
theorem v7146825580542 : checked 42 7146825580542 = true := by decide +kernel
theorem v14293651161086 : checked 43 14293651161086 = true := by decide +kernel
theorem v28587302322174 : checked 44 28587302322174 = true := by decide +kernel
theorem v57174604644350 : checked 45 57174604644350 = true := by decide +kernel
theorem v114349209288702 : checked 46 114349209288702 = true := by decide +kernel
theorem v228698418577406 : checked 47 228698418577406 = true := by decide +kernel
theorem v457396837154814 : checked 48 457396837154814 = true := by decide +kernel
theorem v457396837154815 : checked 48 457396837154815 = true := by decide +kernel
theorem v228698418577407 : checked 47 228698418577407 = true := join 47 228698418577407 (by decide +kernel) v457396837154814 v457396837154815
theorem v114349209288703 : checked 46 114349209288703 = true := join 46 114349209288703 (by decide +kernel) v228698418577406 v228698418577407
theorem v57174604644351 : checked 45 57174604644351 = true := join 45 57174604644351 (by decide +kernel) v114349209288702 v114349209288703
theorem v28587302322175 : checked 44 28587302322175 = true := join 44 28587302322175 (by decide +kernel) v57174604644350 v57174604644351
theorem v14293651161087 : checked 43 14293651161087 = true := join 43 14293651161087 (by decide +kernel) v28587302322174 v28587302322175
theorem v7146825580543 : checked 42 7146825580543 = true := join 42 7146825580543 (by decide +kernel) v14293651161086 v14293651161087
theorem v3573412790271 : checked 41 3573412790271 = true := join 41 3573412790271 (by decide +kernel) v7146825580542 v7146825580543
theorem v1786706395135 : checked 40 1786706395135 = true := join 40 1786706395135 (by decide +kernel) v3573412790270 v3573412790271
theorem v893353197567 : checked 39 893353197567 = true := join 39 893353197567 (by decide +kernel) v1786706395134 v1786706395135
theorem v446676598783 : checked 38 446676598783 = true := join 38 446676598783 (by decide +kernel) v893353197566 v893353197567
theorem v223338299391 : checked 37 223338299391 = true := join 37 223338299391 (by decide +kernel) v446676598782 v446676598783
theorem v111669149695 : checked 36 111669149695 = true := join 36 111669149695 (by decide +kernel) v223338299390 v223338299391
theorem v55834574847 : checked 35 55834574847 = true := join 35 55834574847 (by decide +kernel) v111669149694 v111669149695
theorem v27917287423 : checked 34 27917287423 = true := join 34 27917287423 (by decide +kernel) v55834574846 v55834574847
theorem v13958643711 : checked 33 13958643711 = true := join 33 13958643711 (by decide +kernel) v27917287422 v27917287423
theorem v6979321855 : checked 32 6979321855 = true := join 32 6979321855 (by decide +kernel) v13958643710 v13958643711
theorem v3489660927 : checked 31 3489660927 = true := join 31 3489660927 (by decide +kernel) v6979321854 v6979321855
theorem v1744830463 : checked 30 1744830463 = true := join 30 1744830463 (by decide +kernel) v3489660926 v3489660927
theorem v872415231 : checked 29 872415231 = true := join 29 872415231 (by decide +kernel) v1744830462 v1744830463
theorem v436207615 : checked 28 436207615 = true := join 28 436207615 (by decide +kernel) v872415230 v872415231
theorem v218103807 : checked 27 218103807 = true := join 27 218103807 (by decide +kernel) v436207614 v436207615
theorem v109051903 : checked 26 109051903 = true := join 26 109051903 (by decide +kernel) v218103806 v218103807
theorem v54525951 : checked 25 54525951 = true := join 25 54525951 (by decide +kernel) v109051902 v109051903
theorem v27262975 : checked 24 27262975 = true := join 24 27262975 (by decide +kernel) v54525950 v54525951
theorem v13631487 : checked 23 13631487 = true := join 23 13631487 (by decide +kernel) v27262974 v27262975
theorem v6815743 : checked 22 6815743 = true := join 22 6815743 (by decide +kernel) v13631486 v13631487
theorem v3407871 : checked 21 3407871 = true := join 21 3407871 (by decide +kernel) v6815742 v6815743
theorem v1703935 : checked 20 1703935 = true := join 20 1703935 (by decide +kernel) v3407870 v3407871
theorem v851967 : checked 19 851967 = true := join 19 851967 (by decide +kernel) v1703934 v1703935
theorem v425983 : checked 18 425983 = true := join 18 425983 (by decide +kernel) v851966 v851967
theorem v212991 : checked 17 212991 = true := join 17 212991 (by decide +kernel) v425982 v425983
theorem v106495 : checked 16 106495 = true := join 16 106495 (by decide +kernel) v212990 v212991
theorem v53247 : checked 15 53247 = true := join 15 53247 (by decide +kernel) v106494 v106495
theorem v26623 : checked 14 26623 = true := join 14 26623 (by decide +kernel) v53246 v53247
theorem v13311 : checked 13 13311 = true := join 13 13311 (by decide +kernel) v26622 v26623
theorem v6655 : checked 12 6655 = true := join 12 6655 (by decide +kernel) v13310 v13311
theorem v3327 : checked 11 3327 = true := join 11 3327 (by decide +kernel) v6654 v6655
theorem v104 : checked 6 104 = true := by decide +kernel
theorem v210 : checked 7 210 = true := by decide +kernel
theorem v422 : checked 8 422 = true := by decide +kernel
theorem v846 : checked 9 846 = true := by decide +kernel
theorem v1694 : checked 10 1694 = true := by decide +kernel
theorem v3390 : checked 11 3390 = true := by decide +kernel
theorem v6782 : checked 12 6782 = true := by decide +kernel
theorem v13566 : checked 13 13566 = true := by decide +kernel
theorem v27134 : checked 14 27134 = true := by decide +kernel
theorem v54270 : checked 15 54270 = true := by decide +kernel
theorem v108542 : checked 16 108542 = true := by decide +kernel
theorem v217086 : checked 17 217086 = true := by decide +kernel
theorem v434174 : checked 18 434174 = true := by decide +kernel
theorem v868350 : checked 19 868350 = true := by decide +kernel
theorem v1736702 : checked 20 1736702 = true := by decide +kernel
theorem v3473406 : checked 21 3473406 = true := by decide +kernel
theorem v6946814 : checked 22 6946814 = true := by decide +kernel
theorem v13893630 : checked 23 13893630 = true := by decide +kernel
theorem v27787262 : checked 24 27787262 = true := by decide +kernel
theorem v55574526 : checked 25 55574526 = true := by decide +kernel
theorem v111149054 : checked 26 111149054 = true := by decide +kernel
theorem v222298110 : checked 27 222298110 = true := by decide +kernel
theorem v444596222 : checked 28 444596222 = true := by decide +kernel
theorem v889192446 : checked 29 889192446 = true := by decide +kernel
theorem v889192447 : checked 29 889192447 = true := by decide +kernel
theorem v444596223 : checked 28 444596223 = true := join 28 444596223 (by decide +kernel) v889192446 v889192447
theorem v222298111 : checked 27 222298111 = true := join 27 222298111 (by decide +kernel) v444596222 v444596223
theorem v111149055 : checked 26 111149055 = true := join 26 111149055 (by decide +kernel) v222298110 v222298111
theorem v55574527 : checked 25 55574527 = true := join 25 55574527 (by decide +kernel) v111149054 v111149055
theorem v27787263 : checked 24 27787263 = true := join 24 27787263 (by decide +kernel) v55574526 v55574527
theorem v13893631 : checked 23 13893631 = true := join 23 13893631 (by decide +kernel) v27787262 v27787263
theorem v6946815 : checked 22 6946815 = true := join 22 6946815 (by decide +kernel) v13893630 v13893631
theorem v3473407 : checked 21 3473407 = true := join 21 3473407 (by decide +kernel) v6946814 v6946815
theorem v1736703 : checked 20 1736703 = true := join 20 1736703 (by decide +kernel) v3473406 v3473407
theorem v868351 : checked 19 868351 = true := join 19 868351 (by decide +kernel) v1736702 v1736703
theorem v434175 : checked 18 434175 = true := join 18 434175 (by decide +kernel) v868350 v868351
theorem v217087 : checked 17 217087 = true := join 17 217087 (by decide +kernel) v434174 v434175
theorem v108543 : checked 16 108543 = true := join 16 108543 (by decide +kernel) v217086 v217087
theorem v54271 : checked 15 54271 = true := join 15 54271 (by decide +kernel) v108542 v108543
theorem v27135 : checked 14 27135 = true := join 14 27135 (by decide +kernel) v54270 v54271
theorem v13567 : checked 13 13567 = true := join 13 13567 (by decide +kernel) v27134 v27135
theorem v6783 : checked 12 6783 = true := join 12 6783 (by decide +kernel) v13566 v13567
theorem v3391 : checked 11 3391 = true := join 11 3391 (by decide +kernel) v6782 v6783
theorem v1695 : checked 10 1695 = true := join 10 1695 (by decide +kernel) v3390 v3391
theorem v847 : checked 9 847 = true := join 9 847 (by decide +kernel) v1694 v1695
theorem v423 : checked 8 423 = true := join 8 423 (by decide +kernel) v846 v847
theorem v211 : checked 7 211 = true := join 7 211 (by decide +kernel) v422 v423
theorem v105 : checked 6 105 = true := join 6 105 (by decide +kernel) v210 v211
theorem v52 : checked 5 52 = true := join 5 52 (by decide +kernel) v104 v105

end Erdos789

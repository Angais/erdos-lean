import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v33554412 : checked 24 33554412 = true := by decide +kernel
theorem v67108826 : checked 25 67108826 = true := by decide +kernel
theorem v134217654 : checked 26 134217654 = true := by decide +kernel
theorem v268435310 : checked 27 268435310 = true := by decide +kernel
theorem v536870622 : checked 28 536870622 = true := by decide +kernel
theorem v1073741246 : checked 29 1073741246 = true := by decide +kernel
theorem v2147482494 : checked 30 2147482494 = true := by decide +kernel
theorem v4294964990 : checked 31 4294964990 = true := by decide +kernel
theorem v8589929982 : checked 32 8589929982 = true := by decide +kernel
theorem v17179859966 : checked 33 17179859966 = true := by decide +kernel
theorem v34359719934 : checked 34 34359719934 = true := by decide +kernel
theorem v68719439870 : checked 35 68719439870 = true := by decide +kernel
theorem v137438879742 : checked 36 137438879742 = true := by decide +kernel
theorem v274877759486 : checked 37 274877759486 = true := by decide +kernel
theorem v549755518974 : checked 38 549755518974 = true := by decide +kernel
theorem v1099511037950 : checked 39 1099511037950 = true := by decide +kernel
theorem v2199022075902 : checked 40 2199022075902 = true := by decide +kernel
theorem v2199022075903 : checked 40 2199022075903 = true := by decide +kernel
theorem v1099511037951 : checked 39 1099511037951 = true := join 39 1099511037951 (by decide +kernel) v2199022075902 v2199022075903
theorem v549755518975 : checked 38 549755518975 = true := join 38 549755518975 (by decide +kernel) v1099511037950 v1099511037951
theorem v274877759487 : checked 37 274877759487 = true := join 37 274877759487 (by decide +kernel) v549755518974 v549755518975
theorem v137438879743 : checked 36 137438879743 = true := join 36 137438879743 (by decide +kernel) v274877759486 v274877759487
theorem v68719439871 : checked 35 68719439871 = true := join 35 68719439871 (by decide +kernel) v137438879742 v137438879743
theorem v34359719935 : checked 34 34359719935 = true := join 34 34359719935 (by decide +kernel) v68719439870 v68719439871
theorem v17179859967 : checked 33 17179859967 = true := join 33 17179859967 (by decide +kernel) v34359719934 v34359719935
theorem v8589929983 : checked 32 8589929983 = true := join 32 8589929983 (by decide +kernel) v17179859966 v17179859967
theorem v4294964991 : checked 31 4294964991 = true := join 31 4294964991 (by decide +kernel) v8589929982 v8589929983
theorem v2147482495 : checked 30 2147482495 = true := join 30 2147482495 (by decide +kernel) v4294964990 v4294964991
theorem v1073741247 : checked 29 1073741247 = true := join 29 1073741247 (by decide +kernel) v2147482494 v2147482495
theorem v536870623 : checked 28 536870623 = true := join 28 536870623 (by decide +kernel) v1073741246 v1073741247
theorem v268435311 : checked 27 268435311 = true := join 27 268435311 (by decide +kernel) v536870622 v536870623
theorem v134217655 : checked 26 134217655 = true := join 26 134217655 (by decide +kernel) v268435310 v268435311
theorem v67108827 : checked 25 67108827 = true := join 25 67108827 (by decide +kernel) v134217654 v134217655
theorem v33554413 : checked 24 33554413 = true := join 24 33554413 (by decide +kernel) v67108826 v67108827
theorem v16777206 : checked 23 16777206 = true := join 23 16777206 (by decide +kernel) v33554412 v33554413
theorem v67108828 : checked 25 67108828 = true := by decide +kernel
theorem v134217658 : checked 26 134217658 = true := by decide +kernel
theorem v268435318 : checked 27 268435318 = true := by decide +kernel
theorem v536870638 : checked 28 536870638 = true := by decide +kernel
theorem v1073741278 : checked 29 1073741278 = true := by decide +kernel
theorem v2147482558 : checked 30 2147482558 = true := by decide +kernel
theorem v4294965118 : checked 31 4294965118 = true := by decide +kernel
theorem v8589930238 : checked 32 8589930238 = true := by decide +kernel
theorem v17179860478 : checked 33 17179860478 = true := by decide +kernel
theorem v34359720958 : checked 34 34359720958 = true := by decide +kernel
theorem v68719441918 : checked 35 68719441918 = true := by decide +kernel
theorem v137438883838 : checked 36 137438883838 = true := by decide +kernel
theorem v274877767678 : checked 37 274877767678 = true := by decide +kernel
theorem v549755535358 : checked 38 549755535358 = true := by decide +kernel
theorem v1099511070718 : checked 39 1099511070718 = true := by decide +kernel
theorem v2199022141438 : checked 40 2199022141438 = true := by decide +kernel
theorem v2199022141439 : checked 40 2199022141439 = true := by decide +kernel
theorem v1099511070719 : checked 39 1099511070719 = true := join 39 1099511070719 (by decide +kernel) v2199022141438 v2199022141439
theorem v549755535359 : checked 38 549755535359 = true := join 38 549755535359 (by decide +kernel) v1099511070718 v1099511070719
theorem v274877767679 : checked 37 274877767679 = true := join 37 274877767679 (by decide +kernel) v549755535358 v549755535359
theorem v137438883839 : checked 36 137438883839 = true := join 36 137438883839 (by decide +kernel) v274877767678 v274877767679
theorem v68719441919 : checked 35 68719441919 = true := join 35 68719441919 (by decide +kernel) v137438883838 v137438883839
theorem v34359720959 : checked 34 34359720959 = true := join 34 34359720959 (by decide +kernel) v68719441918 v68719441919
theorem v17179860479 : checked 33 17179860479 = true := join 33 17179860479 (by decide +kernel) v34359720958 v34359720959
theorem v8589930239 : checked 32 8589930239 = true := join 32 8589930239 (by decide +kernel) v17179860478 v17179860479
theorem v4294965119 : checked 31 4294965119 = true := join 31 4294965119 (by decide +kernel) v8589930238 v8589930239
theorem v2147482559 : checked 30 2147482559 = true := join 30 2147482559 (by decide +kernel) v4294965118 v4294965119
theorem v1073741279 : checked 29 1073741279 = true := join 29 1073741279 (by decide +kernel) v2147482558 v2147482559
theorem v536870639 : checked 28 536870639 = true := join 28 536870639 (by decide +kernel) v1073741278 v1073741279
theorem v268435319 : checked 27 268435319 = true := join 27 268435319 (by decide +kernel) v536870638 v536870639
theorem v134217659 : checked 26 134217659 = true := join 26 134217659 (by decide +kernel) v268435318 v268435319
theorem v67108829 : checked 25 67108829 = true := join 25 67108829 (by decide +kernel) v134217658 v134217659
theorem v33554414 : checked 24 33554414 = true := join 24 33554414 (by decide +kernel) v67108828 v67108829
theorem v134217660 : checked 26 134217660 = true := by decide +kernel
theorem v268435322 : checked 27 268435322 = true := by decide +kernel
theorem v536870646 : checked 28 536870646 = true := by decide +kernel
theorem v1073741294 : checked 29 1073741294 = true := by decide +kernel
theorem v2147482590 : checked 30 2147482590 = true := by decide +kernel
theorem v4294965182 : checked 31 4294965182 = true := by decide +kernel
theorem v8589930366 : checked 32 8589930366 = true := by decide +kernel
theorem v17179860734 : checked 33 17179860734 = true := by decide +kernel
theorem v34359721470 : checked 34 34359721470 = true := by decide +kernel
theorem v68719442942 : checked 35 68719442942 = true := by decide +kernel
theorem v137438885886 : checked 36 137438885886 = true := by decide +kernel
theorem v274877771774 : checked 37 274877771774 = true := by decide +kernel
theorem v549755543550 : checked 38 549755543550 = true := by decide +kernel
theorem v1099511087102 : checked 39 1099511087102 = true := by decide +kernel
theorem v2199022174206 : checked 40 2199022174206 = true := by decide +kernel
theorem v2199022174207 : checked 40 2199022174207 = true := by decide +kernel
theorem v1099511087103 : checked 39 1099511087103 = true := join 39 1099511087103 (by decide +kernel) v2199022174206 v2199022174207
theorem v549755543551 : checked 38 549755543551 = true := join 38 549755543551 (by decide +kernel) v1099511087102 v1099511087103
theorem v274877771775 : checked 37 274877771775 = true := join 37 274877771775 (by decide +kernel) v549755543550 v549755543551
theorem v137438885887 : checked 36 137438885887 = true := join 36 137438885887 (by decide +kernel) v274877771774 v274877771775
theorem v68719442943 : checked 35 68719442943 = true := join 35 68719442943 (by decide +kernel) v137438885886 v137438885887
theorem v34359721471 : checked 34 34359721471 = true := join 34 34359721471 (by decide +kernel) v68719442942 v68719442943
theorem v17179860735 : checked 33 17179860735 = true := join 33 17179860735 (by decide +kernel) v34359721470 v34359721471
theorem v8589930367 : checked 32 8589930367 = true := join 32 8589930367 (by decide +kernel) v17179860734 v17179860735
theorem v4294965183 : checked 31 4294965183 = true := join 31 4294965183 (by decide +kernel) v8589930366 v8589930367
theorem v2147482591 : checked 30 2147482591 = true := join 30 2147482591 (by decide +kernel) v4294965182 v4294965183
theorem v1073741295 : checked 29 1073741295 = true := join 29 1073741295 (by decide +kernel) v2147482590 v2147482591
theorem v536870647 : checked 28 536870647 = true := join 28 536870647 (by decide +kernel) v1073741294 v1073741295
theorem v268435323 : checked 27 268435323 = true := join 27 268435323 (by decide +kernel) v536870646 v536870647
theorem v134217661 : checked 26 134217661 = true := join 26 134217661 (by decide +kernel) v268435322 v268435323
theorem v67108830 : checked 25 67108830 = true := join 25 67108830 (by decide +kernel) v134217660 v134217661
theorem v268435324 : checked 27 268435324 = true := by decide +kernel
theorem v536870650 : checked 28 536870650 = true := by decide +kernel
theorem v1073741302 : checked 29 1073741302 = true := by decide +kernel
theorem v2147482606 : checked 30 2147482606 = true := by decide +kernel
theorem v4294965214 : checked 31 4294965214 = true := by decide +kernel
theorem v8589930430 : checked 32 8589930430 = true := by decide +kernel
theorem v17179860862 : checked 33 17179860862 = true := by decide +kernel
theorem v34359721726 : checked 34 34359721726 = true := by decide +kernel
theorem v68719443454 : checked 35 68719443454 = true := by decide +kernel
theorem v137438886910 : checked 36 137438886910 = true := by decide +kernel
theorem v274877773822 : checked 37 274877773822 = true := by decide +kernel
theorem v549755547646 : checked 38 549755547646 = true := by decide +kernel
theorem v1099511095294 : checked 39 1099511095294 = true := by decide +kernel
theorem v1099511095295 : checked 39 1099511095295 = true := by decide +kernel
theorem v549755547647 : checked 38 549755547647 = true := join 38 549755547647 (by decide +kernel) v1099511095294 v1099511095295
theorem v274877773823 : checked 37 274877773823 = true := join 37 274877773823 (by decide +kernel) v549755547646 v549755547647
theorem v137438886911 : checked 36 137438886911 = true := join 36 137438886911 (by decide +kernel) v274877773822 v274877773823
theorem v68719443455 : checked 35 68719443455 = true := join 35 68719443455 (by decide +kernel) v137438886910 v137438886911
theorem v34359721727 : checked 34 34359721727 = true := join 34 34359721727 (by decide +kernel) v68719443454 v68719443455
theorem v17179860863 : checked 33 17179860863 = true := join 33 17179860863 (by decide +kernel) v34359721726 v34359721727
theorem v8589930431 : checked 32 8589930431 = true := join 32 8589930431 (by decide +kernel) v17179860862 v17179860863
theorem v4294965215 : checked 31 4294965215 = true := join 31 4294965215 (by decide +kernel) v8589930430 v8589930431
theorem v2147482607 : checked 30 2147482607 = true := join 30 2147482607 (by decide +kernel) v4294965214 v4294965215
theorem v1073741303 : checked 29 1073741303 = true := join 29 1073741303 (by decide +kernel) v2147482606 v2147482607
theorem v536870651 : checked 28 536870651 = true := join 28 536870651 (by decide +kernel) v1073741302 v1073741303
theorem v268435325 : checked 27 268435325 = true := join 27 268435325 (by decide +kernel) v536870650 v536870651
theorem v134217662 : checked 26 134217662 = true := join 26 134217662 (by decide +kernel) v268435324 v268435325
theorem v536870652 : checked 28 536870652 = true := by decide +kernel
theorem v1073741306 : checked 29 1073741306 = true := by decide +kernel
theorem v2147482614 : checked 30 2147482614 = true := by decide +kernel
theorem v4294965230 : checked 31 4294965230 = true := by decide +kernel
theorem v8589930462 : checked 32 8589930462 = true := by decide +kernel
theorem v17179860926 : checked 33 17179860926 = true := by decide +kernel
theorem v34359721854 : checked 34 34359721854 = true := by decide +kernel
theorem v68719443710 : checked 35 68719443710 = true := by decide +kernel
theorem v137438887422 : checked 36 137438887422 = true := by decide +kernel
theorem v274877774846 : checked 37 274877774846 = true := by decide +kernel
theorem v549755549694 : checked 38 549755549694 = true := by decide +kernel
theorem v1099511099390 : checked 39 1099511099390 = true := by decide +kernel
theorem v2199022198782 : checked 40 2199022198782 = true := by decide +kernel
theorem v4398044397566 : checked 41 4398044397566 = true := by decide +kernel
theorem v4398044397567 : checked 41 4398044397567 = true := by decide +kernel
theorem v2199022198783 : checked 40 2199022198783 = true := join 40 2199022198783 (by decide +kernel) v4398044397566 v4398044397567
theorem v1099511099391 : checked 39 1099511099391 = true := join 39 1099511099391 (by decide +kernel) v2199022198782 v2199022198783
theorem v549755549695 : checked 38 549755549695 = true := join 38 549755549695 (by decide +kernel) v1099511099390 v1099511099391
theorem v274877774847 : checked 37 274877774847 = true := join 37 274877774847 (by decide +kernel) v549755549694 v549755549695
theorem v137438887423 : checked 36 137438887423 = true := join 36 137438887423 (by decide +kernel) v274877774846 v274877774847
theorem v68719443711 : checked 35 68719443711 = true := join 35 68719443711 (by decide +kernel) v137438887422 v137438887423
theorem v34359721855 : checked 34 34359721855 = true := join 34 34359721855 (by decide +kernel) v68719443710 v68719443711
theorem v17179860927 : checked 33 17179860927 = true := join 33 17179860927 (by decide +kernel) v34359721854 v34359721855
theorem v8589930463 : checked 32 8589930463 = true := join 32 8589930463 (by decide +kernel) v17179860926 v17179860927
theorem v4294965231 : checked 31 4294965231 = true := join 31 4294965231 (by decide +kernel) v8589930462 v8589930463
theorem v2147482615 : checked 30 2147482615 = true := join 30 2147482615 (by decide +kernel) v4294965230 v4294965231
theorem v1073741307 : checked 29 1073741307 = true := join 29 1073741307 (by decide +kernel) v2147482614 v2147482615
theorem v536870653 : checked 28 536870653 = true := join 28 536870653 (by decide +kernel) v1073741306 v1073741307
theorem v268435326 : checked 27 268435326 = true := join 27 268435326 (by decide +kernel) v536870652 v536870653

end Erdos789

import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v7160 : checked 12 7160 = true := by decide +kernel
theorem v14322 : checked 13 14322 = true := by decide +kernel
theorem v28646 : checked 14 28646 = true := by decide +kernel
theorem v57294 : checked 15 57294 = true := by decide +kernel
theorem v114590 : checked 16 114590 = true := by decide +kernel
theorem v229182 : checked 17 229182 = true := by decide +kernel
theorem v458366 : checked 18 458366 = true := by decide +kernel
theorem v916734 : checked 19 916734 = true := by decide +kernel
theorem v1833470 : checked 20 1833470 = true := by decide +kernel
theorem v3666942 : checked 21 3666942 = true := by decide +kernel
theorem v7333886 : checked 22 7333886 = true := by decide +kernel
theorem v14667774 : checked 23 14667774 = true := by decide +kernel
theorem v29335550 : checked 24 29335550 = true := by decide +kernel
theorem v58671102 : checked 25 58671102 = true := by decide +kernel
theorem v58671103 : checked 25 58671103 = true := by decide +kernel
theorem v29335551 : checked 24 29335551 = true := join 24 29335551 (by decide +kernel) v58671102 v58671103
theorem v14667775 : checked 23 14667775 = true := join 23 14667775 (by decide +kernel) v29335550 v29335551
theorem v7333887 : checked 22 7333887 = true := join 22 7333887 (by decide +kernel) v14667774 v14667775
theorem v3666943 : checked 21 3666943 = true := join 21 3666943 (by decide +kernel) v7333886 v7333887
theorem v1833471 : checked 20 1833471 = true := join 20 1833471 (by decide +kernel) v3666942 v3666943
theorem v916735 : checked 19 916735 = true := join 19 916735 (by decide +kernel) v1833470 v1833471
theorem v458367 : checked 18 458367 = true := join 18 458367 (by decide +kernel) v916734 v916735
theorem v229183 : checked 17 229183 = true := join 17 229183 (by decide +kernel) v458366 v458367
theorem v114591 : checked 16 114591 = true := join 16 114591 (by decide +kernel) v229182 v229183
theorem v57295 : checked 15 57295 = true := join 15 57295 (by decide +kernel) v114590 v114591
theorem v28647 : checked 14 28647 = true := join 14 28647 (by decide +kernel) v57294 v57295
theorem v14323 : checked 13 14323 = true := join 13 14323 (by decide +kernel) v28646 v28647
theorem v7161 : checked 12 7161 = true := join 12 7161 (by decide +kernel) v14322 v14323
theorem v3580 : checked 11 3580 = true := join 11 3580 (by decide +kernel) v7160 v7161
theorem v14324 : checked 13 14324 = true := by decide +kernel
theorem v28650 : checked 14 28650 = true := by decide +kernel
theorem v57302 : checked 15 57302 = true := by decide +kernel
theorem v114606 : checked 16 114606 = true := by decide +kernel
theorem v229214 : checked 17 229214 = true := by decide +kernel
theorem v458430 : checked 18 458430 = true := by decide +kernel
theorem v916862 : checked 19 916862 = true := by decide +kernel
theorem v1833726 : checked 20 1833726 = true := by decide +kernel
theorem v3667454 : checked 21 3667454 = true := by decide +kernel
theorem v7334910 : checked 22 7334910 = true := by decide +kernel
theorem v7334911 : checked 22 7334911 = true := by decide +kernel
theorem v3667455 : checked 21 3667455 = true := join 21 3667455 (by decide +kernel) v7334910 v7334911
theorem v1833727 : checked 20 1833727 = true := join 20 1833727 (by decide +kernel) v3667454 v3667455
theorem v916863 : checked 19 916863 = true := join 19 916863 (by decide +kernel) v1833726 v1833727
theorem v458431 : checked 18 458431 = true := join 18 458431 (by decide +kernel) v916862 v916863
theorem v229215 : checked 17 229215 = true := join 17 229215 (by decide +kernel) v458430 v458431
theorem v114607 : checked 16 114607 = true := join 16 114607 (by decide +kernel) v229214 v229215
theorem v57303 : checked 15 57303 = true := join 15 57303 (by decide +kernel) v114606 v114607
theorem v28651 : checked 14 28651 = true := join 14 28651 (by decide +kernel) v57302 v57303
theorem v14325 : checked 13 14325 = true := join 13 14325 (by decide +kernel) v28650 v28651
theorem v7162 : checked 12 7162 = true := join 12 7162 (by decide +kernel) v14324 v14325
theorem v28652 : checked 14 28652 = true := by decide +kernel
theorem v57306 : checked 15 57306 = true := by decide +kernel
theorem v114614 : checked 16 114614 = true := by decide +kernel
theorem v229230 : checked 17 229230 = true := by decide +kernel
theorem v458462 : checked 18 458462 = true := by decide +kernel
theorem v916926 : checked 19 916926 = true := by decide +kernel
theorem v1833854 : checked 20 1833854 = true := by decide +kernel
theorem v3667710 : checked 21 3667710 = true := by decide +kernel
theorem v7335422 : checked 22 7335422 = true := by decide +kernel
theorem v14670846 : checked 23 14670846 = true := by decide +kernel
theorem v14670847 : checked 23 14670847 = true := by decide +kernel
theorem v7335423 : checked 22 7335423 = true := join 22 7335423 (by decide +kernel) v14670846 v14670847
theorem v3667711 : checked 21 3667711 = true := join 21 3667711 (by decide +kernel) v7335422 v7335423
theorem v1833855 : checked 20 1833855 = true := join 20 1833855 (by decide +kernel) v3667710 v3667711
theorem v916927 : checked 19 916927 = true := join 19 916927 (by decide +kernel) v1833854 v1833855
theorem v458463 : checked 18 458463 = true := join 18 458463 (by decide +kernel) v916926 v916927
theorem v229231 : checked 17 229231 = true := join 17 229231 (by decide +kernel) v458462 v458463
theorem v114615 : checked 16 114615 = true := join 16 114615 (by decide +kernel) v229230 v229231
theorem v57307 : checked 15 57307 = true := join 15 57307 (by decide +kernel) v114614 v114615
theorem v28653 : checked 14 28653 = true := join 14 28653 (by decide +kernel) v57306 v57307
theorem v14326 : checked 13 14326 = true := join 13 14326 (by decide +kernel) v28652 v28653
theorem v57308 : checked 15 57308 = true := by decide +kernel
theorem v114618 : checked 16 114618 = true := by decide +kernel
theorem v229238 : checked 17 229238 = true := by decide +kernel
theorem v458478 : checked 18 458478 = true := by decide +kernel
theorem v916958 : checked 19 916958 = true := by decide +kernel
theorem v1833918 : checked 20 1833918 = true := by decide +kernel
theorem v3667838 : checked 21 3667838 = true := by decide +kernel
theorem v7335678 : checked 22 7335678 = true := by decide +kernel
theorem v7335679 : checked 22 7335679 = true := by decide +kernel
theorem v3667839 : checked 21 3667839 = true := join 21 3667839 (by decide +kernel) v7335678 v7335679
theorem v1833919 : checked 20 1833919 = true := join 20 1833919 (by decide +kernel) v3667838 v3667839
theorem v916959 : checked 19 916959 = true := join 19 916959 (by decide +kernel) v1833918 v1833919
theorem v458479 : checked 18 458479 = true := join 18 458479 (by decide +kernel) v916958 v916959
theorem v229239 : checked 17 229239 = true := join 17 229239 (by decide +kernel) v458478 v458479
theorem v114619 : checked 16 114619 = true := join 16 114619 (by decide +kernel) v229238 v229239
theorem v57309 : checked 15 57309 = true := join 15 57309 (by decide +kernel) v114618 v114619
theorem v28654 : checked 14 28654 = true := join 14 28654 (by decide +kernel) v57308 v57309
theorem v114620 : checked 16 114620 = true := by decide +kernel
theorem v229242 : checked 17 229242 = true := by decide +kernel
theorem v458486 : checked 18 458486 = true := by decide +kernel
theorem v916974 : checked 19 916974 = true := by decide +kernel
theorem v1833950 : checked 20 1833950 = true := by decide +kernel
theorem v3667902 : checked 21 3667902 = true := by decide +kernel
theorem v7335806 : checked 22 7335806 = true := by decide +kernel
theorem v7335807 : checked 22 7335807 = true := by decide +kernel
theorem v3667903 : checked 21 3667903 = true := join 21 3667903 (by decide +kernel) v7335806 v7335807
theorem v1833951 : checked 20 1833951 = true := join 20 1833951 (by decide +kernel) v3667902 v3667903
theorem v916975 : checked 19 916975 = true := join 19 916975 (by decide +kernel) v1833950 v1833951
theorem v458487 : checked 18 458487 = true := join 18 458487 (by decide +kernel) v916974 v916975
theorem v229243 : checked 17 229243 = true := join 17 229243 (by decide +kernel) v458486 v458487
theorem v114621 : checked 16 114621 = true := join 16 114621 (by decide +kernel) v229242 v229243
theorem v57310 : checked 15 57310 = true := join 15 57310 (by decide +kernel) v114620 v114621
theorem v229244 : checked 17 229244 = true := by decide +kernel
theorem v458490 : checked 18 458490 = true := by decide +kernel
theorem v916982 : checked 19 916982 = true := by decide +kernel
theorem v1833966 : checked 20 1833966 = true := by decide +kernel
theorem v3667934 : checked 21 3667934 = true := by decide +kernel
theorem v7335870 : checked 22 7335870 = true := by decide +kernel
theorem v14671742 : checked 23 14671742 = true := by decide +kernel
theorem v14671743 : checked 23 14671743 = true := by decide +kernel
theorem v7335871 : checked 22 7335871 = true := join 22 7335871 (by decide +kernel) v14671742 v14671743
theorem v3667935 : checked 21 3667935 = true := join 21 3667935 (by decide +kernel) v7335870 v7335871
theorem v1833967 : checked 20 1833967 = true := join 20 1833967 (by decide +kernel) v3667934 v3667935
theorem v916983 : checked 19 916983 = true := join 19 916983 (by decide +kernel) v1833966 v1833967
theorem v458491 : checked 18 458491 = true := join 18 458491 (by decide +kernel) v916982 v916983
theorem v229245 : checked 17 229245 = true := join 17 229245 (by decide +kernel) v458490 v458491
theorem v114622 : checked 16 114622 = true := join 16 114622 (by decide +kernel) v229244 v229245
theorem v229246 : checked 17 229246 = true := by decide +kernel
theorem v916988 : checked 19 916988 = true := by decide +kernel
theorem v1833978 : checked 20 1833978 = true := by decide +kernel
theorem v3667958 : checked 21 3667958 = true := by decide +kernel
theorem v7335918 : checked 22 7335918 = true := by decide +kernel
theorem v14671838 : checked 23 14671838 = true := by decide +kernel
theorem v14671839 : checked 23 14671839 = true := by decide +kernel
theorem v7335919 : checked 22 7335919 = true := join 22 7335919 (by decide +kernel) v14671838 v14671839
theorem v3667959 : checked 21 3667959 = true := join 21 3667959 (by decide +kernel) v7335918 v7335919
theorem v1833979 : checked 20 1833979 = true := join 20 1833979 (by decide +kernel) v3667958 v3667959
theorem v916989 : checked 19 916989 = true := join 19 916989 (by decide +kernel) v1833978 v1833979
theorem v458494 : checked 18 458494 = true := join 18 458494 (by decide +kernel) v916988 v916989
theorem v1833980 : checked 20 1833980 = true := by decide +kernel
theorem v3667962 : checked 21 3667962 = true := by decide +kernel
theorem v7335926 : checked 22 7335926 = true := by decide +kernel
theorem v7335927 : checked 22 7335927 = true := by decide +kernel
theorem v3667963 : checked 21 3667963 = true := join 21 3667963 (by decide +kernel) v7335926 v7335927
theorem v1833981 : checked 20 1833981 = true := join 20 1833981 (by decide +kernel) v3667962 v3667963
theorem v916990 : checked 19 916990 = true := join 19 916990 (by decide +kernel) v1833980 v1833981
theorem v3667964 : checked 21 3667964 = true := by decide +kernel
theorem v7335930 : checked 22 7335930 = true := by decide +kernel
theorem v14671862 : checked 23 14671862 = true := by decide +kernel
theorem v14671863 : checked 23 14671863 = true := by decide +kernel
theorem v7335931 : checked 22 7335931 = true := join 22 7335931 (by decide +kernel) v14671862 v14671863
theorem v3667965 : checked 21 3667965 = true := join 21 3667965 (by decide +kernel) v7335930 v7335931
theorem v1833982 : checked 20 1833982 = true := join 20 1833982 (by decide +kernel) v3667964 v3667965
theorem v7335932 : checked 22 7335932 = true := by decide +kernel
theorem v7335933 : checked 22 7335933 = true := by decide +kernel
theorem v3667966 : checked 21 3667966 = true := join 21 3667966 (by decide +kernel) v7335932 v7335933
theorem v14671868 : checked 23 14671868 = true := by decide +kernel
theorem v29343738 : checked 24 29343738 = true := by decide +kernel
theorem v29343739 : checked 24 29343739 = true := by decide +kernel
theorem v14671869 : checked 23 14671869 = true := join 23 14671869 (by decide +kernel) v29343738 v29343739
theorem v7335934 : checked 22 7335934 = true := join 22 7335934 (by decide +kernel) v14671868 v14671869
theorem v14671870 : checked 23 14671870 = true := by decide +kernel
theorem v58687484 : checked 25 58687484 = true := by decide +kernel
theorem v117374970 : checked 26 117374970 = true := by decide +kernel
theorem v234749942 : checked 27 234749942 = true := by decide +kernel
theorem v234749943 : checked 27 234749943 = true := by decide +kernel
theorem v117374971 : checked 26 117374971 = true := join 26 117374971 (by decide +kernel) v234749942 v234749943
theorem v58687485 : checked 25 58687485 = true := join 25 58687485 (by decide +kernel) v117374970 v117374971
theorem v29343742 : checked 24 29343742 = true := join 24 29343742 (by decide +kernel) v58687484 v58687485
theorem v58687486 : checked 25 58687486 = true := by decide +kernel
theorem v117374974 : checked 26 117374974 = true := by decide +kernel
theorem v234749950 : checked 27 234749950 = true := by decide +kernel
theorem v469499902 : checked 28 469499902 = true := by decide +kernel
theorem v938999806 : checked 29 938999806 = true := by decide +kernel
theorem v1877999614 : checked 30 1877999614 = true := by decide +kernel
theorem v3755999230 : checked 31 3755999230 = true := by decide +kernel
theorem v7511998462 : checked 32 7511998462 = true := by decide +kernel
theorem v15023996926 : checked 33 15023996926 = true := by decide +kernel
theorem v30047993854 : checked 34 30047993854 = true := by decide +kernel
theorem v60095987710 : checked 35 60095987710 = true := by decide +kernel
theorem v120191975422 : checked 36 120191975422 = true := by decide +kernel
theorem v240383950846 : checked 37 240383950846 = true := by decide +kernel
theorem v480767901694 : checked 38 480767901694 = true := by decide +kernel
theorem v961535803390 : checked 39 961535803390 = true := by decide +kernel
theorem v1923071606782 : checked 40 1923071606782 = true := by decide +kernel
theorem v3846143213566 : checked 41 3846143213566 = true := by decide +kernel
theorem v7692286427134 : checked 42 7692286427134 = true := by decide +kernel
theorem v15384572854270 : checked 43 15384572854270 = true := by decide +kernel
theorem v30769145708542 : checked 44 30769145708542 = true := by decide +kernel
theorem v61538291417086 : checked 45 61538291417086 = true := by decide +kernel
theorem v61538291417087 : checked 45 61538291417087 = true := by decide +kernel
theorem v30769145708543 : checked 44 30769145708543 = true := join 44 30769145708543 (by decide +kernel) v61538291417086 v61538291417087
theorem v15384572854271 : checked 43 15384572854271 = true := join 43 15384572854271 (by decide +kernel) v30769145708542 v30769145708543
theorem v7692286427135 : checked 42 7692286427135 = true := join 42 7692286427135 (by decide +kernel) v15384572854270 v15384572854271
theorem v3846143213567 : checked 41 3846143213567 = true := join 41 3846143213567 (by decide +kernel) v7692286427134 v7692286427135
theorem v1923071606783 : checked 40 1923071606783 = true := join 40 1923071606783 (by decide +kernel) v3846143213566 v3846143213567
theorem v961535803391 : checked 39 961535803391 = true := join 39 961535803391 (by decide +kernel) v1923071606782 v1923071606783
theorem v480767901695 : checked 38 480767901695 = true := join 38 480767901695 (by decide +kernel) v961535803390 v961535803391
theorem v240383950847 : checked 37 240383950847 = true := join 37 240383950847 (by decide +kernel) v480767901694 v480767901695
theorem v120191975423 : checked 36 120191975423 = true := join 36 120191975423 (by decide +kernel) v240383950846 v240383950847
theorem v60095987711 : checked 35 60095987711 = true := join 35 60095987711 (by decide +kernel) v120191975422 v120191975423
theorem v30047993855 : checked 34 30047993855 = true := join 34 30047993855 (by decide +kernel) v60095987710 v60095987711
theorem v15023996927 : checked 33 15023996927 = true := join 33 15023996927 (by decide +kernel) v30047993854 v30047993855
theorem v7511998463 : checked 32 7511998463 = true := join 32 7511998463 (by decide +kernel) v15023996926 v15023996927
theorem v3755999231 : checked 31 3755999231 = true := join 31 3755999231 (by decide +kernel) v7511998462 v7511998463
theorem v1877999615 : checked 30 1877999615 = true := join 30 1877999615 (by decide +kernel) v3755999230 v3755999231
theorem v938999807 : checked 29 938999807 = true := join 29 938999807 (by decide +kernel) v1877999614 v1877999615
theorem v469499903 : checked 28 469499903 = true := join 28 469499903 (by decide +kernel) v938999806 v938999807
theorem v234749951 : checked 27 234749951 = true := join 27 234749951 (by decide +kernel) v469499902 v469499903
theorem v117374975 : checked 26 117374975 = true := join 26 117374975 (by decide +kernel) v234749950 v234749951
theorem v58687487 : checked 25 58687487 = true := join 25 58687487 (by decide +kernel) v117374974 v117374975
theorem v29343743 : checked 24 29343743 = true := join 24 29343743 (by decide +kernel) v58687486 v58687487
theorem v14671871 : checked 23 14671871 = true := join 23 14671871 (by decide +kernel) v29343742 v29343743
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

end Erdos789

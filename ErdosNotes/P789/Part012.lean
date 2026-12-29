import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v391164 : checked 18 391164 = true := by decide +kernel
theorem v782330 : checked 19 782330 = true := by decide +kernel
theorem v1564662 : checked 20 1564662 = true := by decide +kernel
theorem v3129326 : checked 21 3129326 = true := by decide +kernel
theorem v6258654 : checked 22 6258654 = true := by decide +kernel
theorem v12517310 : checked 23 12517310 = true := by decide +kernel
theorem v25034622 : checked 24 25034622 = true := by decide +kernel
theorem v50069246 : checked 25 50069246 = true := by decide +kernel
theorem v100138494 : checked 26 100138494 = true := by decide +kernel
theorem v200276990 : checked 27 200276990 = true := by decide +kernel
theorem v400553982 : checked 28 400553982 = true := by decide +kernel
theorem v801107966 : checked 29 801107966 = true := by decide +kernel
theorem v1602215934 : checked 30 1602215934 = true := by decide +kernel
theorem v3204431870 : checked 31 3204431870 = true := by decide +kernel
theorem v6408863742 : checked 32 6408863742 = true := by decide +kernel
theorem v12817727486 : checked 33 12817727486 = true := by decide +kernel
theorem v25635454974 : checked 34 25635454974 = true := by decide +kernel
theorem v51270909950 : checked 35 51270909950 = true := by decide +kernel
theorem v102541819902 : checked 36 102541819902 = true := by decide +kernel
theorem v205083639806 : checked 37 205083639806 = true := by decide +kernel
theorem v205083639807 : checked 37 205083639807 = true := by decide +kernel
theorem v102541819903 : checked 36 102541819903 = true := join 36 102541819903 (by decide +kernel) v205083639806 v205083639807
theorem v51270909951 : checked 35 51270909951 = true := join 35 51270909951 (by decide +kernel) v102541819902 v102541819903
theorem v25635454975 : checked 34 25635454975 = true := join 34 25635454975 (by decide +kernel) v51270909950 v51270909951
theorem v12817727487 : checked 33 12817727487 = true := join 33 12817727487 (by decide +kernel) v25635454974 v25635454975
theorem v6408863743 : checked 32 6408863743 = true := join 32 6408863743 (by decide +kernel) v12817727486 v12817727487
theorem v3204431871 : checked 31 3204431871 = true := join 31 3204431871 (by decide +kernel) v6408863742 v6408863743
theorem v1602215935 : checked 30 1602215935 = true := join 30 1602215935 (by decide +kernel) v3204431870 v3204431871
theorem v801107967 : checked 29 801107967 = true := join 29 801107967 (by decide +kernel) v1602215934 v1602215935
theorem v400553983 : checked 28 400553983 = true := join 28 400553983 (by decide +kernel) v801107966 v801107967
theorem v200276991 : checked 27 200276991 = true := join 27 200276991 (by decide +kernel) v400553982 v400553983
theorem v100138495 : checked 26 100138495 = true := join 26 100138495 (by decide +kernel) v200276990 v200276991
theorem v50069247 : checked 25 50069247 = true := join 25 50069247 (by decide +kernel) v100138494 v100138495
theorem v25034623 : checked 24 25034623 = true := join 24 25034623 (by decide +kernel) v50069246 v50069247
theorem v12517311 : checked 23 12517311 = true := join 23 12517311 (by decide +kernel) v25034622 v25034623
theorem v6258655 : checked 22 6258655 = true := join 22 6258655 (by decide +kernel) v12517310 v12517311
theorem v3129327 : checked 21 3129327 = true := join 21 3129327 (by decide +kernel) v6258654 v6258655
theorem v1564663 : checked 20 1564663 = true := join 20 1564663 (by decide +kernel) v3129326 v3129327
theorem v782331 : checked 19 782331 = true := join 19 782331 (by decide +kernel) v1564662 v1564663
theorem v391165 : checked 18 391165 = true := join 18 391165 (by decide +kernel) v782330 v782331
theorem v195582 : checked 17 195582 = true := join 17 195582 (by decide +kernel) v391164 v391165
theorem v782332 : checked 19 782332 = true := by decide +kernel
theorem v1564666 : checked 20 1564666 = true := by decide +kernel
theorem v3129334 : checked 21 3129334 = true := by decide +kernel
theorem v6258670 : checked 22 6258670 = true := by decide +kernel
theorem v12517342 : checked 23 12517342 = true := by decide +kernel
theorem v25034686 : checked 24 25034686 = true := by decide +kernel
theorem v50069374 : checked 25 50069374 = true := by decide +kernel
theorem v100138750 : checked 26 100138750 = true := by decide +kernel
theorem v200277502 : checked 27 200277502 = true := by decide +kernel
theorem v200277503 : checked 27 200277503 = true := by decide +kernel
theorem v100138751 : checked 26 100138751 = true := join 26 100138751 (by decide +kernel) v200277502 v200277503
theorem v50069375 : checked 25 50069375 = true := join 25 50069375 (by decide +kernel) v100138750 v100138751
theorem v25034687 : checked 24 25034687 = true := join 24 25034687 (by decide +kernel) v50069374 v50069375
theorem v12517343 : checked 23 12517343 = true := join 23 12517343 (by decide +kernel) v25034686 v25034687
theorem v6258671 : checked 22 6258671 = true := join 22 6258671 (by decide +kernel) v12517342 v12517343
theorem v3129335 : checked 21 3129335 = true := join 21 3129335 (by decide +kernel) v6258670 v6258671
theorem v1564667 : checked 20 1564667 = true := join 20 1564667 (by decide +kernel) v3129334 v3129335
theorem v782333 : checked 19 782333 = true := join 19 782333 (by decide +kernel) v1564666 v1564667
theorem v391166 : checked 18 391166 = true := join 18 391166 (by decide +kernel) v782332 v782333
theorem v1564668 : checked 20 1564668 = true := by decide +kernel
theorem v3129338 : checked 21 3129338 = true := by decide +kernel
theorem v6258678 : checked 22 6258678 = true := by decide +kernel
theorem v12517358 : checked 23 12517358 = true := by decide +kernel
theorem v25034718 : checked 24 25034718 = true := by decide +kernel
theorem v50069438 : checked 25 50069438 = true := by decide +kernel
theorem v100138878 : checked 26 100138878 = true := by decide +kernel
theorem v200277758 : checked 27 200277758 = true := by decide +kernel
theorem v400555518 : checked 28 400555518 = true := by decide +kernel
theorem v801111038 : checked 29 801111038 = true := by decide +kernel
theorem v1602222078 : checked 30 1602222078 = true := by decide +kernel
theorem v3204444158 : checked 31 3204444158 = true := by decide +kernel
theorem v3204444159 : checked 31 3204444159 = true := by decide +kernel
theorem v1602222079 : checked 30 1602222079 = true := join 30 1602222079 (by decide +kernel) v3204444158 v3204444159
theorem v801111039 : checked 29 801111039 = true := join 29 801111039 (by decide +kernel) v1602222078 v1602222079
theorem v400555519 : checked 28 400555519 = true := join 28 400555519 (by decide +kernel) v801111038 v801111039
theorem v200277759 : checked 27 200277759 = true := join 27 200277759 (by decide +kernel) v400555518 v400555519
theorem v100138879 : checked 26 100138879 = true := join 26 100138879 (by decide +kernel) v200277758 v200277759
theorem v50069439 : checked 25 50069439 = true := join 25 50069439 (by decide +kernel) v100138878 v100138879
theorem v25034719 : checked 24 25034719 = true := join 24 25034719 (by decide +kernel) v50069438 v50069439
theorem v12517359 : checked 23 12517359 = true := join 23 12517359 (by decide +kernel) v25034718 v25034719
theorem v6258679 : checked 22 6258679 = true := join 22 6258679 (by decide +kernel) v12517358 v12517359
theorem v3129339 : checked 21 3129339 = true := join 21 3129339 (by decide +kernel) v6258678 v6258679
theorem v1564669 : checked 20 1564669 = true := join 20 1564669 (by decide +kernel) v3129338 v3129339
theorem v782334 : checked 19 782334 = true := join 19 782334 (by decide +kernel) v1564668 v1564669
theorem v3129340 : checked 21 3129340 = true := by decide +kernel
theorem v6258682 : checked 22 6258682 = true := by decide +kernel
theorem v12517366 : checked 23 12517366 = true := by decide +kernel
theorem v25034734 : checked 24 25034734 = true := by decide +kernel
theorem v50069470 : checked 25 50069470 = true := by decide +kernel
theorem v100138942 : checked 26 100138942 = true := by decide +kernel
theorem v200277886 : checked 27 200277886 = true := by decide +kernel
theorem v200277887 : checked 27 200277887 = true := by decide +kernel
theorem v100138943 : checked 26 100138943 = true := join 26 100138943 (by decide +kernel) v200277886 v200277887
theorem v50069471 : checked 25 50069471 = true := join 25 50069471 (by decide +kernel) v100138942 v100138943
theorem v25034735 : checked 24 25034735 = true := join 24 25034735 (by decide +kernel) v50069470 v50069471
theorem v12517367 : checked 23 12517367 = true := join 23 12517367 (by decide +kernel) v25034734 v25034735
theorem v6258683 : checked 22 6258683 = true := join 22 6258683 (by decide +kernel) v12517366 v12517367
theorem v3129341 : checked 21 3129341 = true := join 21 3129341 (by decide +kernel) v6258682 v6258683
theorem v1564670 : checked 20 1564670 = true := join 20 1564670 (by decide +kernel) v3129340 v3129341
theorem v6258684 : checked 22 6258684 = true := by decide +kernel
theorem v12517370 : checked 23 12517370 = true := by decide +kernel
theorem v25034742 : checked 24 25034742 = true := by decide +kernel
theorem v50069486 : checked 25 50069486 = true := by decide +kernel
theorem v100138974 : checked 26 100138974 = true := by decide +kernel
theorem v200277950 : checked 27 200277950 = true := by decide +kernel
theorem v400555902 : checked 28 400555902 = true := by decide +kernel
theorem v801111806 : checked 29 801111806 = true := by decide +kernel
theorem v1602223614 : checked 30 1602223614 = true := by decide +kernel
theorem v3204447230 : checked 31 3204447230 = true := by decide +kernel
theorem v6408894462 : checked 32 6408894462 = true := by decide +kernel
theorem v12817788926 : checked 33 12817788926 = true := by decide +kernel
theorem v25635577854 : checked 34 25635577854 = true := by decide +kernel
theorem v51271155710 : checked 35 51271155710 = true := by decide +kernel
theorem v51271155711 : checked 35 51271155711 = true := by decide +kernel
theorem v25635577855 : checked 34 25635577855 = true := join 34 25635577855 (by decide +kernel) v51271155710 v51271155711
theorem v12817788927 : checked 33 12817788927 = true := join 33 12817788927 (by decide +kernel) v25635577854 v25635577855
theorem v6408894463 : checked 32 6408894463 = true := join 32 6408894463 (by decide +kernel) v12817788926 v12817788927
theorem v3204447231 : checked 31 3204447231 = true := join 31 3204447231 (by decide +kernel) v6408894462 v6408894463
theorem v1602223615 : checked 30 1602223615 = true := join 30 1602223615 (by decide +kernel) v3204447230 v3204447231
theorem v801111807 : checked 29 801111807 = true := join 29 801111807 (by decide +kernel) v1602223614 v1602223615
theorem v400555903 : checked 28 400555903 = true := join 28 400555903 (by decide +kernel) v801111806 v801111807
theorem v200277951 : checked 27 200277951 = true := join 27 200277951 (by decide +kernel) v400555902 v400555903
theorem v100138975 : checked 26 100138975 = true := join 26 100138975 (by decide +kernel) v200277950 v200277951
theorem v50069487 : checked 25 50069487 = true := join 25 50069487 (by decide +kernel) v100138974 v100138975
theorem v25034743 : checked 24 25034743 = true := join 24 25034743 (by decide +kernel) v50069486 v50069487
theorem v12517371 : checked 23 12517371 = true := join 23 12517371 (by decide +kernel) v25034742 v25034743
theorem v6258685 : checked 22 6258685 = true := join 22 6258685 (by decide +kernel) v12517370 v12517371
theorem v3129342 : checked 21 3129342 = true := join 21 3129342 (by decide +kernel) v6258684 v6258685
theorem v12517372 : checked 23 12517372 = true := by decide +kernel
theorem v25034746 : checked 24 25034746 = true := by decide +kernel
theorem v50069494 : checked 25 50069494 = true := by decide +kernel
theorem v100138990 : checked 26 100138990 = true := by decide +kernel
theorem v200277982 : checked 27 200277982 = true := by decide +kernel
theorem v400555966 : checked 28 400555966 = true := by decide +kernel
theorem v801111934 : checked 29 801111934 = true := by decide +kernel
theorem v801111935 : checked 29 801111935 = true := by decide +kernel
theorem v400555967 : checked 28 400555967 = true := join 28 400555967 (by decide +kernel) v801111934 v801111935
theorem v200277983 : checked 27 200277983 = true := join 27 200277983 (by decide +kernel) v400555966 v400555967
theorem v100138991 : checked 26 100138991 = true := join 26 100138991 (by decide +kernel) v200277982 v200277983
theorem v50069495 : checked 25 50069495 = true := join 25 50069495 (by decide +kernel) v100138990 v100138991
theorem v25034747 : checked 24 25034747 = true := join 24 25034747 (by decide +kernel) v50069494 v50069495
theorem v12517373 : checked 23 12517373 = true := join 23 12517373 (by decide +kernel) v25034746 v25034747
theorem v6258686 : checked 22 6258686 = true := join 22 6258686 (by decide +kernel) v12517372 v12517373
theorem v25034748 : checked 24 25034748 = true := by decide +kernel
theorem v50069498 : checked 25 50069498 = true := by decide +kernel
theorem v100138998 : checked 26 100138998 = true := by decide +kernel
theorem v200277998 : checked 27 200277998 = true := by decide +kernel
theorem v400555998 : checked 28 400555998 = true := by decide +kernel
theorem v801111998 : checked 29 801111998 = true := by decide +kernel
theorem v801111999 : checked 29 801111999 = true := by decide +kernel
theorem v400555999 : checked 28 400555999 = true := join 28 400555999 (by decide +kernel) v801111998 v801111999
theorem v200277999 : checked 27 200277999 = true := join 27 200277999 (by decide +kernel) v400555998 v400555999
theorem v100138999 : checked 26 100138999 = true := join 26 100138999 (by decide +kernel) v200277998 v200277999
theorem v50069499 : checked 25 50069499 = true := join 25 50069499 (by decide +kernel) v100138998 v100138999
theorem v25034749 : checked 24 25034749 = true := join 24 25034749 (by decide +kernel) v50069498 v50069499
theorem v12517374 : checked 23 12517374 = true := join 23 12517374 (by decide +kernel) v25034748 v25034749
theorem v50069500 : checked 25 50069500 = true := by decide +kernel
theorem v100139002 : checked 26 100139002 = true := by decide +kernel
theorem v200278006 : checked 27 200278006 = true := by decide +kernel
theorem v400556014 : checked 28 400556014 = true := by decide +kernel
theorem v801112030 : checked 29 801112030 = true := by decide +kernel
theorem v801112031 : checked 29 801112031 = true := by decide +kernel
theorem v400556015 : checked 28 400556015 = true := join 28 400556015 (by decide +kernel) v801112030 v801112031
theorem v200278007 : checked 27 200278007 = true := join 27 200278007 (by decide +kernel) v400556014 v400556015
theorem v100139003 : checked 26 100139003 = true := join 26 100139003 (by decide +kernel) v200278006 v200278007
theorem v50069501 : checked 25 50069501 = true := join 25 50069501 (by decide +kernel) v100139002 v100139003
theorem v25034750 : checked 24 25034750 = true := join 24 25034750 (by decide +kernel) v50069500 v50069501
theorem v100139004 : checked 26 100139004 = true := by decide +kernel
theorem v200278010 : checked 27 200278010 = true := by decide +kernel
theorem v400556022 : checked 28 400556022 = true := by decide +kernel
theorem v801112046 : checked 29 801112046 = true := by decide +kernel
theorem v801112047 : checked 29 801112047 = true := by decide +kernel
theorem v400556023 : checked 28 400556023 = true := join 28 400556023 (by decide +kernel) v801112046 v801112047
theorem v200278011 : checked 27 200278011 = true := join 27 200278011 (by decide +kernel) v400556022 v400556023
theorem v100139005 : checked 26 100139005 = true := join 26 100139005 (by decide +kernel) v200278010 v200278011
theorem v50069502 : checked 25 50069502 = true := join 25 50069502 (by decide +kernel) v100139004 v100139005
theorem v200278012 : checked 27 200278012 = true := by decide +kernel
theorem v400556026 : checked 28 400556026 = true := by decide +kernel
theorem v801112054 : checked 29 801112054 = true := by decide +kernel
theorem v1602224110 : checked 30 1602224110 = true := by decide +kernel
theorem v3204448222 : checked 31 3204448222 = true := by decide +kernel
theorem v6408896446 : checked 32 6408896446 = true := by decide +kernel
theorem v6408896447 : checked 32 6408896447 = true := by decide +kernel
theorem v3204448223 : checked 31 3204448223 = true := join 31 3204448223 (by decide +kernel) v6408896446 v6408896447
theorem v1602224111 : checked 30 1602224111 = true := join 30 1602224111 (by decide +kernel) v3204448222 v3204448223
theorem v801112055 : checked 29 801112055 = true := join 29 801112055 (by decide +kernel) v1602224110 v1602224111
theorem v400556027 : checked 28 400556027 = true := join 28 400556027 (by decide +kernel) v801112054 v801112055
theorem v200278013 : checked 27 200278013 = true := join 27 200278013 (by decide +kernel) v400556026 v400556027
theorem v100139006 : checked 26 100139006 = true := join 26 100139006 (by decide +kernel) v200278012 v200278013
theorem v400556028 : checked 28 400556028 = true := by decide +kernel
theorem v801112058 : checked 29 801112058 = true := by decide +kernel
theorem v1602224118 : checked 30 1602224118 = true := by decide +kernel
theorem v1602224119 : checked 30 1602224119 = true := by decide +kernel
theorem v801112059 : checked 29 801112059 = true := join 29 801112059 (by decide +kernel) v1602224118 v1602224119
theorem v400556029 : checked 28 400556029 = true := join 28 400556029 (by decide +kernel) v801112058 v801112059
theorem v200278014 : checked 27 200278014 = true := join 27 200278014 (by decide +kernel) v400556028 v400556029
theorem v400556030 : checked 28 400556030 = true := by decide +kernel
theorem v1602224124 : checked 30 1602224124 = true := by decide +kernel
theorem v3204448250 : checked 31 3204448250 = true := by decide +kernel
theorem v3204448251 : checked 31 3204448251 = true := by decide +kernel
theorem v1602224125 : checked 30 1602224125 = true := join 30 1602224125 (by decide +kernel) v3204448250 v3204448251
theorem v801112062 : checked 29 801112062 = true := join 29 801112062 (by decide +kernel) v1602224124 v1602224125
theorem v1602224126 : checked 30 1602224126 = true := by decide +kernel
theorem v3204448254 : checked 31 3204448254 = true := by decide +kernel
theorem v6408896510 : checked 32 6408896510 = true := by decide +kernel
theorem v12817793022 : checked 33 12817793022 = true := by decide +kernel
theorem v25635586046 : checked 34 25635586046 = true := by decide +kernel
theorem v51271172094 : checked 35 51271172094 = true := by decide +kernel
theorem v102542344190 : checked 36 102542344190 = true := by decide +kernel
theorem v205084688382 : checked 37 205084688382 = true := by decide +kernel
theorem v410169376766 : checked 38 410169376766 = true := by decide +kernel
theorem v820338753534 : checked 39 820338753534 = true := by decide +kernel
theorem v1640677507070 : checked 40 1640677507070 = true := by decide +kernel
theorem v3281355014142 : checked 41 3281355014142 = true := by decide +kernel
theorem v6562710028286 : checked 42 6562710028286 = true := by decide +kernel
theorem v13125420056574 : checked 43 13125420056574 = true := by decide +kernel
theorem v26250840113150 : checked 44 26250840113150 = true := by decide +kernel
theorem v52501680226302 : checked 45 52501680226302 = true := by decide +kernel
theorem v105003360452606 : checked 46 105003360452606 = true := by decide +kernel
theorem v210006720905214 : checked 47 210006720905214 = true := by decide +kernel
theorem v420013441810430 : checked 48 420013441810430 = true := by decide +kernel
theorem v840026883620862 : checked 49 840026883620862 = true := by decide +kernel
theorem v840026883620863 : checked 49 840026883620863 = true := by decide +kernel
theorem v420013441810431 : checked 48 420013441810431 = true := join 48 420013441810431 (by decide +kernel) v840026883620862 v840026883620863
theorem v210006720905215 : checked 47 210006720905215 = true := join 47 210006720905215 (by decide +kernel) v420013441810430 v420013441810431
theorem v105003360452607 : checked 46 105003360452607 = true := join 46 105003360452607 (by decide +kernel) v210006720905214 v210006720905215
theorem v52501680226303 : checked 45 52501680226303 = true := join 45 52501680226303 (by decide +kernel) v105003360452606 v105003360452607
theorem v26250840113151 : checked 44 26250840113151 = true := join 44 26250840113151 (by decide +kernel) v52501680226302 v52501680226303
theorem v13125420056575 : checked 43 13125420056575 = true := join 43 13125420056575 (by decide +kernel) v26250840113150 v26250840113151
theorem v6562710028287 : checked 42 6562710028287 = true := join 42 6562710028287 (by decide +kernel) v13125420056574 v13125420056575
theorem v3281355014143 : checked 41 3281355014143 = true := join 41 3281355014143 (by decide +kernel) v6562710028286 v6562710028287
theorem v1640677507071 : checked 40 1640677507071 = true := join 40 1640677507071 (by decide +kernel) v3281355014142 v3281355014143
theorem v820338753535 : checked 39 820338753535 = true := join 39 820338753535 (by decide +kernel) v1640677507070 v1640677507071
theorem v410169376767 : checked 38 410169376767 = true := join 38 410169376767 (by decide +kernel) v820338753534 v820338753535
theorem v205084688383 : checked 37 205084688383 = true := join 37 205084688383 (by decide +kernel) v410169376766 v410169376767
theorem v102542344191 : checked 36 102542344191 = true := join 36 102542344191 (by decide +kernel) v205084688382 v205084688383
theorem v51271172095 : checked 35 51271172095 = true := join 35 51271172095 (by decide +kernel) v102542344190 v102542344191
theorem v25635586047 : checked 34 25635586047 = true := join 34 25635586047 (by decide +kernel) v51271172094 v51271172095
theorem v12817793023 : checked 33 12817793023 = true := join 33 12817793023 (by decide +kernel) v25635586046 v25635586047
theorem v6408896511 : checked 32 6408896511 = true := join 32 6408896511 (by decide +kernel) v12817793022 v12817793023
theorem v3204448255 : checked 31 3204448255 = true := join 31 3204448255 (by decide +kernel) v6408896510 v6408896511
theorem v1602224127 : checked 30 1602224127 = true := join 30 1602224127 (by decide +kernel) v3204448254 v3204448255
theorem v801112063 : checked 29 801112063 = true := join 29 801112063 (by decide +kernel) v1602224126 v1602224127
theorem v400556031 : checked 28 400556031 = true := join 28 400556031 (by decide +kernel) v801112062 v801112063
theorem v200278015 : checked 27 200278015 = true := join 27 200278015 (by decide +kernel) v400556030 v400556031
theorem v100139007 : checked 26 100139007 = true := join 26 100139007 (by decide +kernel) v200278014 v200278015
theorem v50069503 : checked 25 50069503 = true := join 25 50069503 (by decide +kernel) v100139006 v100139007
theorem v25034751 : checked 24 25034751 = true := join 24 25034751 (by decide +kernel) v50069502 v50069503
theorem v12517375 : checked 23 12517375 = true := join 23 12517375 (by decide +kernel) v25034750 v25034751
theorem v6258687 : checked 22 6258687 = true := join 22 6258687 (by decide +kernel) v12517374 v12517375
theorem v3129343 : checked 21 3129343 = true := join 21 3129343 (by decide +kernel) v6258686 v6258687
theorem v1564671 : checked 20 1564671 = true := join 20 1564671 (by decide +kernel) v3129342 v3129343
theorem v782335 : checked 19 782335 = true := join 19 782335 (by decide +kernel) v1564670 v1564671
theorem v391167 : checked 18 391167 = true := join 18 391167 (by decide +kernel) v782334 v782335
theorem v195583 : checked 17 195583 = true := join 17 195583 (by decide +kernel) v391166 v391167
theorem v97791 : checked 16 97791 = true := join 16 97791 (by decide +kernel) v195582 v195583
theorem v1528 : checked 10 1528 = true := by decide +kernel
theorem v3058 : checked 11 3058 = true := by decide +kernel
theorem v6118 : checked 12 6118 = true := by decide +kernel
theorem v12238 : checked 13 12238 = true := by decide +kernel
theorem v24478 : checked 14 24478 = true := by decide +kernel
theorem v48958 : checked 15 48958 = true := by decide +kernel
theorem v97918 : checked 16 97918 = true := by decide +kernel
theorem v195838 : checked 17 195838 = true := by decide +kernel
theorem v391678 : checked 18 391678 = true := by decide +kernel
theorem v783358 : checked 19 783358 = true := by decide +kernel
theorem v1566718 : checked 20 1566718 = true := by decide +kernel
theorem v3133438 : checked 21 3133438 = true := by decide +kernel
theorem v6266878 : checked 22 6266878 = true := by decide +kernel
theorem v12533758 : checked 23 12533758 = true := by decide +kernel
theorem v25067518 : checked 24 25067518 = true := by decide +kernel
theorem v50135038 : checked 25 50135038 = true := by decide +kernel
theorem v100270078 : checked 26 100270078 = true := by decide +kernel
theorem v200540158 : checked 27 200540158 = true := by decide +kernel
theorem v401080318 : checked 28 401080318 = true := by decide +kernel
theorem v802160638 : checked 29 802160638 = true := by decide +kernel
theorem v802160639 : checked 29 802160639 = true := by decide +kernel
theorem v401080319 : checked 28 401080319 = true := join 28 401080319 (by decide +kernel) v802160638 v802160639
theorem v200540159 : checked 27 200540159 = true := join 27 200540159 (by decide +kernel) v401080318 v401080319
theorem v100270079 : checked 26 100270079 = true := join 26 100270079 (by decide +kernel) v200540158 v200540159
theorem v50135039 : checked 25 50135039 = true := join 25 50135039 (by decide +kernel) v100270078 v100270079
theorem v25067519 : checked 24 25067519 = true := join 24 25067519 (by decide +kernel) v50135038 v50135039
theorem v12533759 : checked 23 12533759 = true := join 23 12533759 (by decide +kernel) v25067518 v25067519
theorem v6266879 : checked 22 6266879 = true := join 22 6266879 (by decide +kernel) v12533758 v12533759
theorem v3133439 : checked 21 3133439 = true := join 21 3133439 (by decide +kernel) v6266878 v6266879
theorem v1566719 : checked 20 1566719 = true := join 20 1566719 (by decide +kernel) v3133438 v3133439
theorem v783359 : checked 19 783359 = true := join 19 783359 (by decide +kernel) v1566718 v1566719
theorem v391679 : checked 18 391679 = true := join 18 391679 (by decide +kernel) v783358 v783359
theorem v195839 : checked 17 195839 = true := join 17 195839 (by decide +kernel) v391678 v391679
theorem v97919 : checked 16 97919 = true := join 16 97919 (by decide +kernel) v195838 v195839
theorem v48959 : checked 15 48959 = true := join 15 48959 (by decide +kernel) v97918 v97919
theorem v24479 : checked 14 24479 = true := join 14 24479 (by decide +kernel) v48958 v48959
theorem v12239 : checked 13 12239 = true := join 13 12239 (by decide +kernel) v24478 v24479
theorem v6119 : checked 12 6119 = true := join 12 6119 (by decide +kernel) v12238 v12239
theorem v3059 : checked 11 3059 = true := join 11 3059 (by decide +kernel) v6118 v6119
theorem v1529 : checked 10 1529 = true := join 10 1529 (by decide +kernel) v3058 v3059
theorem v764 : checked 9 764 = true := join 9 764 (by decide +kernel) v1528 v1529
theorem v3060 : checked 11 3060 = true := by decide +kernel
theorem v6122 : checked 12 6122 = true := by decide +kernel
theorem v12246 : checked 13 12246 = true := by decide +kernel
theorem v24494 : checked 14 24494 = true := by decide +kernel
theorem v48990 : checked 15 48990 = true := by decide +kernel
theorem v97982 : checked 16 97982 = true := by decide +kernel
theorem v195966 : checked 17 195966 = true := by decide +kernel
theorem v391934 : checked 18 391934 = true := by decide +kernel
theorem v783870 : checked 19 783870 = true := by decide +kernel
theorem v1567742 : checked 20 1567742 = true := by decide +kernel
theorem v3135486 : checked 21 3135486 = true := by decide +kernel
theorem v6270974 : checked 22 6270974 = true := by decide +kernel
theorem v12541950 : checked 23 12541950 = true := by decide +kernel
theorem v25083902 : checked 24 25083902 = true := by decide +kernel
theorem v50167806 : checked 25 50167806 = true := by decide +kernel
theorem v100335614 : checked 26 100335614 = true := by decide +kernel
theorem v200671230 : checked 27 200671230 = true := by decide +kernel
theorem v401342462 : checked 28 401342462 = true := by decide +kernel
theorem v802684926 : checked 29 802684926 = true := by decide +kernel
theorem v1605369854 : checked 30 1605369854 = true := by decide +kernel
theorem v1605369855 : checked 30 1605369855 = true := by decide +kernel
theorem v802684927 : checked 29 802684927 = true := join 29 802684927 (by decide +kernel) v1605369854 v1605369855
theorem v401342463 : checked 28 401342463 = true := join 28 401342463 (by decide +kernel) v802684926 v802684927
theorem v200671231 : checked 27 200671231 = true := join 27 200671231 (by decide +kernel) v401342462 v401342463
theorem v100335615 : checked 26 100335615 = true := join 26 100335615 (by decide +kernel) v200671230 v200671231
theorem v50167807 : checked 25 50167807 = true := join 25 50167807 (by decide +kernel) v100335614 v100335615
theorem v25083903 : checked 24 25083903 = true := join 24 25083903 (by decide +kernel) v50167806 v50167807
theorem v12541951 : checked 23 12541951 = true := join 23 12541951 (by decide +kernel) v25083902 v25083903
theorem v6270975 : checked 22 6270975 = true := join 22 6270975 (by decide +kernel) v12541950 v12541951
theorem v3135487 : checked 21 3135487 = true := join 21 3135487 (by decide +kernel) v6270974 v6270975
theorem v1567743 : checked 20 1567743 = true := join 20 1567743 (by decide +kernel) v3135486 v3135487
theorem v783871 : checked 19 783871 = true := join 19 783871 (by decide +kernel) v1567742 v1567743
theorem v391935 : checked 18 391935 = true := join 18 391935 (by decide +kernel) v783870 v783871
theorem v195967 : checked 17 195967 = true := join 17 195967 (by decide +kernel) v391934 v391935
theorem v97983 : checked 16 97983 = true := join 16 97983 (by decide +kernel) v195966 v195967
theorem v48991 : checked 15 48991 = true := join 15 48991 (by decide +kernel) v97982 v97983
theorem v24495 : checked 14 24495 = true := join 14 24495 (by decide +kernel) v48990 v48991
theorem v12247 : checked 13 12247 = true := join 13 12247 (by decide +kernel) v24494 v24495
theorem v6123 : checked 12 6123 = true := join 12 6123 (by decide +kernel) v12246 v12247
theorem v3061 : checked 11 3061 = true := join 11 3061 (by decide +kernel) v6122 v6123
theorem v1530 : checked 10 1530 = true := join 10 1530 (by decide +kernel) v3060 v3061

end Erdos789

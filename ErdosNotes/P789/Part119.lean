import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v16368 : checked 13 16368 = true := by decide +kernel
theorem v32738 : checked 14 32738 = true := by decide +kernel
theorem v65478 : checked 15 65478 = true := by decide +kernel
theorem v130958 : checked 16 130958 = true := by decide +kernel
theorem v261918 : checked 17 261918 = true := by decide +kernel
theorem v523838 : checked 18 523838 = true := by decide +kernel
theorem v523839 : checked 18 523839 = true := by decide +kernel
theorem v261919 : checked 17 261919 = true := join 17 261919 (by decide +kernel) v523838 v523839
theorem v130959 : checked 16 130959 = true := join 16 130959 (by decide +kernel) v261918 v261919
theorem v65479 : checked 15 65479 = true := join 15 65479 (by decide +kernel) v130958 v130959
theorem v32739 : checked 14 32739 = true := join 14 32739 (by decide +kernel) v65478 v65479
theorem v16369 : checked 13 16369 = true := join 13 16369 (by decide +kernel) v32738 v32739
theorem v8184 : checked 12 8184 = true := join 12 8184 (by decide +kernel) v16368 v16369
theorem v16370 : checked 13 16370 = true := by decide +kernel
theorem v32742 : checked 14 32742 = true := by decide +kernel
theorem v65486 : checked 15 65486 = true := by decide +kernel
theorem v130974 : checked 16 130974 = true := by decide +kernel
theorem v261950 : checked 17 261950 = true := by decide +kernel
theorem v523902 : checked 18 523902 = true := by decide +kernel
theorem v1047806 : checked 19 1047806 = true := by decide +kernel
theorem v2095614 : checked 20 2095614 = true := by decide +kernel
theorem v4191230 : checked 21 4191230 = true := by decide +kernel
theorem v8382462 : checked 22 8382462 = true := by decide +kernel
theorem v16764926 : checked 23 16764926 = true := by decide +kernel
theorem v33529854 : checked 24 33529854 = true := by decide +kernel
theorem v67059710 : checked 25 67059710 = true := by decide +kernel
theorem v134119422 : checked 26 134119422 = true := by decide +kernel
theorem v268238846 : checked 27 268238846 = true := by decide +kernel
theorem v536477694 : checked 28 536477694 = true := by decide +kernel
theorem v1072955390 : checked 29 1072955390 = true := by decide +kernel
theorem v2145910782 : checked 30 2145910782 = true := by decide +kernel
theorem v4291821566 : checked 31 4291821566 = true := by decide +kernel
theorem v8583643134 : checked 32 8583643134 = true := by decide +kernel
theorem v17167286270 : checked 33 17167286270 = true := by decide +kernel
theorem v34334572542 : checked 34 34334572542 = true := by decide +kernel
theorem v68669145086 : checked 35 68669145086 = true := by decide +kernel
theorem v137338290174 : checked 36 137338290174 = true := by decide +kernel
theorem v274676580350 : checked 37 274676580350 = true := by decide +kernel
theorem v549353160702 : checked 38 549353160702 = true := by decide +kernel
theorem v1098706321406 : checked 39 1098706321406 = true := by decide +kernel
theorem v2197412642814 : checked 40 2197412642814 = true := by decide +kernel
theorem v4394825285630 : checked 41 4394825285630 = true := by decide +kernel
theorem v8789650571262 : checked 42 8789650571262 = true := by decide +kernel
theorem v8789650571263 : checked 42 8789650571263 = true := by decide +kernel
theorem v4394825285631 : checked 41 4394825285631 = true := join 41 4394825285631 (by decide +kernel) v8789650571262 v8789650571263
theorem v2197412642815 : checked 40 2197412642815 = true := join 40 2197412642815 (by decide +kernel) v4394825285630 v4394825285631
theorem v1098706321407 : checked 39 1098706321407 = true := join 39 1098706321407 (by decide +kernel) v2197412642814 v2197412642815
theorem v549353160703 : checked 38 549353160703 = true := join 38 549353160703 (by decide +kernel) v1098706321406 v1098706321407
theorem v274676580351 : checked 37 274676580351 = true := join 37 274676580351 (by decide +kernel) v549353160702 v549353160703
theorem v137338290175 : checked 36 137338290175 = true := join 36 137338290175 (by decide +kernel) v274676580350 v274676580351
theorem v68669145087 : checked 35 68669145087 = true := join 35 68669145087 (by decide +kernel) v137338290174 v137338290175
theorem v34334572543 : checked 34 34334572543 = true := join 34 34334572543 (by decide +kernel) v68669145086 v68669145087
theorem v17167286271 : checked 33 17167286271 = true := join 33 17167286271 (by decide +kernel) v34334572542 v34334572543
theorem v8583643135 : checked 32 8583643135 = true := join 32 8583643135 (by decide +kernel) v17167286270 v17167286271
theorem v4291821567 : checked 31 4291821567 = true := join 31 4291821567 (by decide +kernel) v8583643134 v8583643135
theorem v2145910783 : checked 30 2145910783 = true := join 30 2145910783 (by decide +kernel) v4291821566 v4291821567
theorem v1072955391 : checked 29 1072955391 = true := join 29 1072955391 (by decide +kernel) v2145910782 v2145910783
theorem v536477695 : checked 28 536477695 = true := join 28 536477695 (by decide +kernel) v1072955390 v1072955391
theorem v268238847 : checked 27 268238847 = true := join 27 268238847 (by decide +kernel) v536477694 v536477695
theorem v134119423 : checked 26 134119423 = true := join 26 134119423 (by decide +kernel) v268238846 v268238847
theorem v67059711 : checked 25 67059711 = true := join 25 67059711 (by decide +kernel) v134119422 v134119423
theorem v33529855 : checked 24 33529855 = true := join 24 33529855 (by decide +kernel) v67059710 v67059711
theorem v16764927 : checked 23 16764927 = true := join 23 16764927 (by decide +kernel) v33529854 v33529855
theorem v8382463 : checked 22 8382463 = true := join 22 8382463 (by decide +kernel) v16764926 v16764927
theorem v4191231 : checked 21 4191231 = true := join 21 4191231 (by decide +kernel) v8382462 v8382463
theorem v2095615 : checked 20 2095615 = true := join 20 2095615 (by decide +kernel) v4191230 v4191231
theorem v1047807 : checked 19 1047807 = true := join 19 1047807 (by decide +kernel) v2095614 v2095615
theorem v523903 : checked 18 523903 = true := join 18 523903 (by decide +kernel) v1047806 v1047807
theorem v261951 : checked 17 261951 = true := join 17 261951 (by decide +kernel) v523902 v523903
theorem v130975 : checked 16 130975 = true := join 16 130975 (by decide +kernel) v261950 v261951
theorem v65487 : checked 15 65487 = true := join 15 65487 (by decide +kernel) v130974 v130975
theorem v32743 : checked 14 32743 = true := join 14 32743 (by decide +kernel) v65486 v65487
theorem v16371 : checked 13 16371 = true := join 13 16371 (by decide +kernel) v32742 v32743
theorem v8185 : checked 12 8185 = true := join 12 8185 (by decide +kernel) v16370 v16371
theorem v4092 : checked 11 4092 = true := join 11 4092 (by decide +kernel) v8184 v8185
theorem v16372 : checked 13 16372 = true := by decide +kernel
theorem v32746 : checked 14 32746 = true := by decide +kernel
theorem v65494 : checked 15 65494 = true := by decide +kernel
theorem v130990 : checked 16 130990 = true := by decide +kernel
theorem v261982 : checked 17 261982 = true := by decide +kernel
theorem v523966 : checked 18 523966 = true := by decide +kernel
theorem v1047934 : checked 19 1047934 = true := by decide +kernel
theorem v2095870 : checked 20 2095870 = true := by decide +kernel
theorem v4191742 : checked 21 4191742 = true := by decide +kernel
theorem v8383486 : checked 22 8383486 = true := by decide +kernel
theorem v16766974 : checked 23 16766974 = true := by decide +kernel
theorem v33533950 : checked 24 33533950 = true := by decide +kernel
theorem v67067902 : checked 25 67067902 = true := by decide +kernel
theorem v134135806 : checked 26 134135806 = true := by decide +kernel
theorem v268271614 : checked 27 268271614 = true := by decide +kernel
theorem v536543230 : checked 28 536543230 = true := by decide +kernel
theorem v1073086462 : checked 29 1073086462 = true := by decide +kernel
theorem v2146172926 : checked 30 2146172926 = true := by decide +kernel
theorem v4292345854 : checked 31 4292345854 = true := by decide +kernel
theorem v8584691710 : checked 32 8584691710 = true := by decide +kernel
theorem v17169383422 : checked 33 17169383422 = true := by decide +kernel
theorem v34338766846 : checked 34 34338766846 = true := by decide +kernel
theorem v68677533694 : checked 35 68677533694 = true := by decide +kernel
theorem v137355067390 : checked 36 137355067390 = true := by decide +kernel
theorem v274710134782 : checked 37 274710134782 = true := by decide +kernel
theorem v549420269566 : checked 38 549420269566 = true := by decide +kernel
theorem v1098840539134 : checked 39 1098840539134 = true := by decide +kernel
theorem v2197681078270 : checked 40 2197681078270 = true := by decide +kernel
theorem v2197681078271 : checked 40 2197681078271 = true := by decide +kernel
theorem v1098840539135 : checked 39 1098840539135 = true := join 39 1098840539135 (by decide +kernel) v2197681078270 v2197681078271
theorem v549420269567 : checked 38 549420269567 = true := join 38 549420269567 (by decide +kernel) v1098840539134 v1098840539135
theorem v274710134783 : checked 37 274710134783 = true := join 37 274710134783 (by decide +kernel) v549420269566 v549420269567
theorem v137355067391 : checked 36 137355067391 = true := join 36 137355067391 (by decide +kernel) v274710134782 v274710134783
theorem v68677533695 : checked 35 68677533695 = true := join 35 68677533695 (by decide +kernel) v137355067390 v137355067391
theorem v34338766847 : checked 34 34338766847 = true := join 34 34338766847 (by decide +kernel) v68677533694 v68677533695
theorem v17169383423 : checked 33 17169383423 = true := join 33 17169383423 (by decide +kernel) v34338766846 v34338766847
theorem v8584691711 : checked 32 8584691711 = true := join 32 8584691711 (by decide +kernel) v17169383422 v17169383423
theorem v4292345855 : checked 31 4292345855 = true := join 31 4292345855 (by decide +kernel) v8584691710 v8584691711
theorem v2146172927 : checked 30 2146172927 = true := join 30 2146172927 (by decide +kernel) v4292345854 v4292345855
theorem v1073086463 : checked 29 1073086463 = true := join 29 1073086463 (by decide +kernel) v2146172926 v2146172927
theorem v536543231 : checked 28 536543231 = true := join 28 536543231 (by decide +kernel) v1073086462 v1073086463
theorem v268271615 : checked 27 268271615 = true := join 27 268271615 (by decide +kernel) v536543230 v536543231
theorem v134135807 : checked 26 134135807 = true := join 26 134135807 (by decide +kernel) v268271614 v268271615
theorem v67067903 : checked 25 67067903 = true := join 25 67067903 (by decide +kernel) v134135806 v134135807
theorem v33533951 : checked 24 33533951 = true := join 24 33533951 (by decide +kernel) v67067902 v67067903
theorem v16766975 : checked 23 16766975 = true := join 23 16766975 (by decide +kernel) v33533950 v33533951
theorem v8383487 : checked 22 8383487 = true := join 22 8383487 (by decide +kernel) v16766974 v16766975
theorem v4191743 : checked 21 4191743 = true := join 21 4191743 (by decide +kernel) v8383486 v8383487
theorem v2095871 : checked 20 2095871 = true := join 20 2095871 (by decide +kernel) v4191742 v4191743
theorem v1047935 : checked 19 1047935 = true := join 19 1047935 (by decide +kernel) v2095870 v2095871
theorem v523967 : checked 18 523967 = true := join 18 523967 (by decide +kernel) v1047934 v1047935
theorem v261983 : checked 17 261983 = true := join 17 261983 (by decide +kernel) v523966 v523967
theorem v130991 : checked 16 130991 = true := join 16 130991 (by decide +kernel) v261982 v261983
theorem v65495 : checked 15 65495 = true := join 15 65495 (by decide +kernel) v130990 v130991
theorem v32747 : checked 14 32747 = true := join 14 32747 (by decide +kernel) v65494 v65495
theorem v16373 : checked 13 16373 = true := join 13 16373 (by decide +kernel) v32746 v32747
theorem v8186 : checked 12 8186 = true := join 12 8186 (by decide +kernel) v16372 v16373
theorem v32748 : checked 14 32748 = true := by decide +kernel
theorem v65498 : checked 15 65498 = true := by decide +kernel
theorem v130998 : checked 16 130998 = true := by decide +kernel
theorem v261998 : checked 17 261998 = true := by decide +kernel
theorem v523998 : checked 18 523998 = true := by decide +kernel
theorem v1047998 : checked 19 1047998 = true := by decide +kernel
theorem v2095998 : checked 20 2095998 = true := by decide +kernel
theorem v4191998 : checked 21 4191998 = true := by decide +kernel
theorem v8383998 : checked 22 8383998 = true := by decide +kernel
theorem v16767998 : checked 23 16767998 = true := by decide +kernel
theorem v33535998 : checked 24 33535998 = true := by decide +kernel
theorem v67071998 : checked 25 67071998 = true := by decide +kernel
theorem v134143998 : checked 26 134143998 = true := by decide +kernel
theorem v268287998 : checked 27 268287998 = true := by decide +kernel
theorem v536575998 : checked 28 536575998 = true := by decide +kernel
theorem v1073151998 : checked 29 1073151998 = true := by decide +kernel
theorem v2146303998 : checked 30 2146303998 = true := by decide +kernel
theorem v4292607998 : checked 31 4292607998 = true := by decide +kernel
theorem v8585215998 : checked 32 8585215998 = true := by decide +kernel
theorem v17170431998 : checked 33 17170431998 = true := by decide +kernel
theorem v34340863998 : checked 34 34340863998 = true := by decide +kernel
theorem v68681727998 : checked 35 68681727998 = true := by decide +kernel
theorem v137363455998 : checked 36 137363455998 = true := by decide +kernel
theorem v274726911998 : checked 37 274726911998 = true := by decide +kernel
theorem v549453823998 : checked 38 549453823998 = true := by decide +kernel
theorem v1098907647998 : checked 39 1098907647998 = true := by decide +kernel
theorem v2197815295998 : checked 40 2197815295998 = true := by decide +kernel
theorem v4395630591998 : checked 41 4395630591998 = true := by decide +kernel
theorem v8791261183998 : checked 42 8791261183998 = true := by decide +kernel
theorem v8791261183999 : checked 42 8791261183999 = true := by decide +kernel
theorem v4395630591999 : checked 41 4395630591999 = true := join 41 4395630591999 (by decide +kernel) v8791261183998 v8791261183999
theorem v2197815295999 : checked 40 2197815295999 = true := join 40 2197815295999 (by decide +kernel) v4395630591998 v4395630591999
theorem v1098907647999 : checked 39 1098907647999 = true := join 39 1098907647999 (by decide +kernel) v2197815295998 v2197815295999
theorem v549453823999 : checked 38 549453823999 = true := join 38 549453823999 (by decide +kernel) v1098907647998 v1098907647999
theorem v274726911999 : checked 37 274726911999 = true := join 37 274726911999 (by decide +kernel) v549453823998 v549453823999
theorem v137363455999 : checked 36 137363455999 = true := join 36 137363455999 (by decide +kernel) v274726911998 v274726911999
theorem v68681727999 : checked 35 68681727999 = true := join 35 68681727999 (by decide +kernel) v137363455998 v137363455999
theorem v34340863999 : checked 34 34340863999 = true := join 34 34340863999 (by decide +kernel) v68681727998 v68681727999
theorem v17170431999 : checked 33 17170431999 = true := join 33 17170431999 (by decide +kernel) v34340863998 v34340863999
theorem v8585215999 : checked 32 8585215999 = true := join 32 8585215999 (by decide +kernel) v17170431998 v17170431999
theorem v4292607999 : checked 31 4292607999 = true := join 31 4292607999 (by decide +kernel) v8585215998 v8585215999
theorem v2146303999 : checked 30 2146303999 = true := join 30 2146303999 (by decide +kernel) v4292607998 v4292607999
theorem v1073151999 : checked 29 1073151999 = true := join 29 1073151999 (by decide +kernel) v2146303998 v2146303999
theorem v536575999 : checked 28 536575999 = true := join 28 536575999 (by decide +kernel) v1073151998 v1073151999
theorem v268287999 : checked 27 268287999 = true := join 27 268287999 (by decide +kernel) v536575998 v536575999
theorem v134143999 : checked 26 134143999 = true := join 26 134143999 (by decide +kernel) v268287998 v268287999
theorem v67071999 : checked 25 67071999 = true := join 25 67071999 (by decide +kernel) v134143998 v134143999
theorem v33535999 : checked 24 33535999 = true := join 24 33535999 (by decide +kernel) v67071998 v67071999
theorem v16767999 : checked 23 16767999 = true := join 23 16767999 (by decide +kernel) v33535998 v33535999
theorem v8383999 : checked 22 8383999 = true := join 22 8383999 (by decide +kernel) v16767998 v16767999
theorem v4191999 : checked 21 4191999 = true := join 21 4191999 (by decide +kernel) v8383998 v8383999
theorem v2095999 : checked 20 2095999 = true := join 20 2095999 (by decide +kernel) v4191998 v4191999
theorem v1047999 : checked 19 1047999 = true := join 19 1047999 (by decide +kernel) v2095998 v2095999
theorem v523999 : checked 18 523999 = true := join 18 523999 (by decide +kernel) v1047998 v1047999
theorem v261999 : checked 17 261999 = true := join 17 261999 (by decide +kernel) v523998 v523999
theorem v130999 : checked 16 130999 = true := join 16 130999 (by decide +kernel) v261998 v261999
theorem v65499 : checked 15 65499 = true := join 15 65499 (by decide +kernel) v130998 v130999
theorem v32749 : checked 14 32749 = true := join 14 32749 (by decide +kernel) v65498 v65499
theorem v16374 : checked 13 16374 = true := join 13 16374 (by decide +kernel) v32748 v32749
theorem v65500 : checked 15 65500 = true := by decide +kernel
theorem v131002 : checked 16 131002 = true := by decide +kernel
theorem v262006 : checked 17 262006 = true := by decide +kernel
theorem v524014 : checked 18 524014 = true := by decide +kernel
theorem v1048030 : checked 19 1048030 = true := by decide +kernel
theorem v2096062 : checked 20 2096062 = true := by decide +kernel
theorem v4192126 : checked 21 4192126 = true := by decide +kernel
theorem v8384254 : checked 22 8384254 = true := by decide +kernel
theorem v16768510 : checked 23 16768510 = true := by decide +kernel
theorem v33537022 : checked 24 33537022 = true := by decide +kernel
theorem v67074046 : checked 25 67074046 = true := by decide +kernel
theorem v134148094 : checked 26 134148094 = true := by decide +kernel
theorem v268296190 : checked 27 268296190 = true := by decide +kernel
theorem v536592382 : checked 28 536592382 = true := by decide +kernel
theorem v1073184766 : checked 29 1073184766 = true := by decide +kernel
theorem v2146369534 : checked 30 2146369534 = true := by decide +kernel
theorem v4292739070 : checked 31 4292739070 = true := by decide +kernel
theorem v8585478142 : checked 32 8585478142 = true := by decide +kernel
theorem v17170956286 : checked 33 17170956286 = true := by decide +kernel
theorem v34341912574 : checked 34 34341912574 = true := by decide +kernel
theorem v68683825150 : checked 35 68683825150 = true := by decide +kernel
theorem v137367650302 : checked 36 137367650302 = true := by decide +kernel
theorem v274735300606 : checked 37 274735300606 = true := by decide +kernel
theorem v549470601214 : checked 38 549470601214 = true := by decide +kernel
theorem v1098941202430 : checked 39 1098941202430 = true := by decide +kernel
theorem v2197882404862 : checked 40 2197882404862 = true := by decide +kernel
theorem v4395764809726 : checked 41 4395764809726 = true := by decide +kernel
theorem v4395764809727 : checked 41 4395764809727 = true := by decide +kernel
theorem v2197882404863 : checked 40 2197882404863 = true := join 40 2197882404863 (by decide +kernel) v4395764809726 v4395764809727
theorem v1098941202431 : checked 39 1098941202431 = true := join 39 1098941202431 (by decide +kernel) v2197882404862 v2197882404863
theorem v549470601215 : checked 38 549470601215 = true := join 38 549470601215 (by decide +kernel) v1098941202430 v1098941202431
theorem v274735300607 : checked 37 274735300607 = true := join 37 274735300607 (by decide +kernel) v549470601214 v549470601215
theorem v137367650303 : checked 36 137367650303 = true := join 36 137367650303 (by decide +kernel) v274735300606 v274735300607
theorem v68683825151 : checked 35 68683825151 = true := join 35 68683825151 (by decide +kernel) v137367650302 v137367650303
theorem v34341912575 : checked 34 34341912575 = true := join 34 34341912575 (by decide +kernel) v68683825150 v68683825151
theorem v17170956287 : checked 33 17170956287 = true := join 33 17170956287 (by decide +kernel) v34341912574 v34341912575
theorem v8585478143 : checked 32 8585478143 = true := join 32 8585478143 (by decide +kernel) v17170956286 v17170956287
theorem v4292739071 : checked 31 4292739071 = true := join 31 4292739071 (by decide +kernel) v8585478142 v8585478143
theorem v2146369535 : checked 30 2146369535 = true := join 30 2146369535 (by decide +kernel) v4292739070 v4292739071
theorem v1073184767 : checked 29 1073184767 = true := join 29 1073184767 (by decide +kernel) v2146369534 v2146369535
theorem v536592383 : checked 28 536592383 = true := join 28 536592383 (by decide +kernel) v1073184766 v1073184767
theorem v268296191 : checked 27 268296191 = true := join 27 268296191 (by decide +kernel) v536592382 v536592383
theorem v134148095 : checked 26 134148095 = true := join 26 134148095 (by decide +kernel) v268296190 v268296191
theorem v67074047 : checked 25 67074047 = true := join 25 67074047 (by decide +kernel) v134148094 v134148095
theorem v33537023 : checked 24 33537023 = true := join 24 33537023 (by decide +kernel) v67074046 v67074047
theorem v16768511 : checked 23 16768511 = true := join 23 16768511 (by decide +kernel) v33537022 v33537023
theorem v8384255 : checked 22 8384255 = true := join 22 8384255 (by decide +kernel) v16768510 v16768511
theorem v4192127 : checked 21 4192127 = true := join 21 4192127 (by decide +kernel) v8384254 v8384255
theorem v2096063 : checked 20 2096063 = true := join 20 2096063 (by decide +kernel) v4192126 v4192127
theorem v1048031 : checked 19 1048031 = true := join 19 1048031 (by decide +kernel) v2096062 v2096063
theorem v524015 : checked 18 524015 = true := join 18 524015 (by decide +kernel) v1048030 v1048031
theorem v262007 : checked 17 262007 = true := join 17 262007 (by decide +kernel) v524014 v524015
theorem v131003 : checked 16 131003 = true := join 16 131003 (by decide +kernel) v262006 v262007
theorem v65501 : checked 15 65501 = true := join 15 65501 (by decide +kernel) v131002 v131003
theorem v32750 : checked 14 32750 = true := join 14 32750 (by decide +kernel) v65500 v65501

end Erdos789

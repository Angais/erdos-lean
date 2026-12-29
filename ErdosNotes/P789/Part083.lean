import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v496 : checked 8 496 = true := by decide +kernel
theorem v994 : checked 9 994 = true := by decide +kernel
theorem v1990 : checked 10 1990 = true := by decide +kernel
theorem v3982 : checked 11 3982 = true := by decide +kernel
theorem v7966 : checked 12 7966 = true := by decide +kernel
theorem v15934 : checked 13 15934 = true := by decide +kernel
theorem v31870 : checked 14 31870 = true := by decide +kernel
theorem v63742 : checked 15 63742 = true := by decide +kernel
theorem v127486 : checked 16 127486 = true := by decide +kernel
theorem v254974 : checked 17 254974 = true := by decide +kernel
theorem v509950 : checked 18 509950 = true := by decide +kernel
theorem v1019902 : checked 19 1019902 = true := by decide +kernel
theorem v2039806 : checked 20 2039806 = true := by decide +kernel
theorem v4079614 : checked 21 4079614 = true := by decide +kernel
theorem v8159230 : checked 22 8159230 = true := by decide +kernel
theorem v16318462 : checked 23 16318462 = true := by decide +kernel
theorem v32636926 : checked 24 32636926 = true := by decide +kernel
theorem v65273854 : checked 25 65273854 = true := by decide +kernel
theorem v130547710 : checked 26 130547710 = true := by decide +kernel
theorem v261095422 : checked 27 261095422 = true := by decide +kernel
theorem v522190846 : checked 28 522190846 = true := by decide +kernel
theorem v1044381694 : checked 29 1044381694 = true := by decide +kernel
theorem v2088763390 : checked 30 2088763390 = true := by decide +kernel
theorem v2088763391 : checked 30 2088763391 = true := by decide +kernel
theorem v1044381695 : checked 29 1044381695 = true := join 29 1044381695 (by decide +kernel) v2088763390 v2088763391
theorem v522190847 : checked 28 522190847 = true := join 28 522190847 (by decide +kernel) v1044381694 v1044381695
theorem v261095423 : checked 27 261095423 = true := join 27 261095423 (by decide +kernel) v522190846 v522190847
theorem v130547711 : checked 26 130547711 = true := join 26 130547711 (by decide +kernel) v261095422 v261095423
theorem v65273855 : checked 25 65273855 = true := join 25 65273855 (by decide +kernel) v130547710 v130547711
theorem v32636927 : checked 24 32636927 = true := join 24 32636927 (by decide +kernel) v65273854 v65273855
theorem v16318463 : checked 23 16318463 = true := join 23 16318463 (by decide +kernel) v32636926 v32636927
theorem v8159231 : checked 22 8159231 = true := join 22 8159231 (by decide +kernel) v16318462 v16318463
theorem v4079615 : checked 21 4079615 = true := join 21 4079615 (by decide +kernel) v8159230 v8159231
theorem v2039807 : checked 20 2039807 = true := join 20 2039807 (by decide +kernel) v4079614 v4079615
theorem v1019903 : checked 19 1019903 = true := join 19 1019903 (by decide +kernel) v2039806 v2039807
theorem v509951 : checked 18 509951 = true := join 18 509951 (by decide +kernel) v1019902 v1019903
theorem v254975 : checked 17 254975 = true := join 17 254975 (by decide +kernel) v509950 v509951
theorem v127487 : checked 16 127487 = true := join 16 127487 (by decide +kernel) v254974 v254975
theorem v63743 : checked 15 63743 = true := join 15 63743 (by decide +kernel) v127486 v127487
theorem v31871 : checked 14 31871 = true := join 14 31871 (by decide +kernel) v63742 v63743
theorem v15935 : checked 13 15935 = true := join 13 15935 (by decide +kernel) v31870 v31871
theorem v7967 : checked 12 7967 = true := join 12 7967 (by decide +kernel) v15934 v15935
theorem v3983 : checked 11 3983 = true := join 11 3983 (by decide +kernel) v7966 v7967
theorem v1991 : checked 10 1991 = true := join 10 1991 (by decide +kernel) v3982 v3983
theorem v995 : checked 9 995 = true := join 9 995 (by decide +kernel) v1990 v1991
theorem v497 : checked 8 497 = true := join 8 497 (by decide +kernel) v994 v995
theorem v248 : checked 7 248 = true := join 7 248 (by decide +kernel) v496 v497
theorem v996 : checked 9 996 = true := by decide +kernel
theorem v1994 : checked 10 1994 = true := by decide +kernel
theorem v3990 : checked 11 3990 = true := by decide +kernel
theorem v7982 : checked 12 7982 = true := by decide +kernel
theorem v15966 : checked 13 15966 = true := by decide +kernel
theorem v31934 : checked 14 31934 = true := by decide +kernel
theorem v63870 : checked 15 63870 = true := by decide +kernel
theorem v127742 : checked 16 127742 = true := by decide +kernel
theorem v255486 : checked 17 255486 = true := by decide +kernel
theorem v510974 : checked 18 510974 = true := by decide +kernel
theorem v1021950 : checked 19 1021950 = true := by decide +kernel
theorem v2043902 : checked 20 2043902 = true := by decide +kernel
theorem v2043903 : checked 20 2043903 = true := by decide +kernel
theorem v1021951 : checked 19 1021951 = true := join 19 1021951 (by decide +kernel) v2043902 v2043903
theorem v510975 : checked 18 510975 = true := join 18 510975 (by decide +kernel) v1021950 v1021951
theorem v255487 : checked 17 255487 = true := join 17 255487 (by decide +kernel) v510974 v510975
theorem v127743 : checked 16 127743 = true := join 16 127743 (by decide +kernel) v255486 v255487
theorem v63871 : checked 15 63871 = true := join 15 63871 (by decide +kernel) v127742 v127743
theorem v31935 : checked 14 31935 = true := join 14 31935 (by decide +kernel) v63870 v63871
theorem v15967 : checked 13 15967 = true := join 13 15967 (by decide +kernel) v31934 v31935
theorem v7983 : checked 12 7983 = true := join 12 7983 (by decide +kernel) v15966 v15967
theorem v3991 : checked 11 3991 = true := join 11 3991 (by decide +kernel) v7982 v7983
theorem v1995 : checked 10 1995 = true := join 10 1995 (by decide +kernel) v3990 v3991
theorem v997 : checked 9 997 = true := join 9 997 (by decide +kernel) v1994 v1995
theorem v498 : checked 8 498 = true := join 8 498 (by decide +kernel) v996 v997
theorem v1996 : checked 10 1996 = true := by decide +kernel
theorem v3994 : checked 11 3994 = true := by decide +kernel
theorem v7990 : checked 12 7990 = true := by decide +kernel
theorem v15982 : checked 13 15982 = true := by decide +kernel
theorem v31966 : checked 14 31966 = true := by decide +kernel
theorem v63934 : checked 15 63934 = true := by decide +kernel
theorem v127870 : checked 16 127870 = true := by decide +kernel
theorem v255742 : checked 17 255742 = true := by decide +kernel
theorem v511486 : checked 18 511486 = true := by decide +kernel
theorem v511487 : checked 18 511487 = true := by decide +kernel
theorem v255743 : checked 17 255743 = true := join 17 255743 (by decide +kernel) v511486 v511487
theorem v127871 : checked 16 127871 = true := join 16 127871 (by decide +kernel) v255742 v255743
theorem v63935 : checked 15 63935 = true := join 15 63935 (by decide +kernel) v127870 v127871
theorem v31967 : checked 14 31967 = true := join 14 31967 (by decide +kernel) v63934 v63935
theorem v15983 : checked 13 15983 = true := join 13 15983 (by decide +kernel) v31966 v31967
theorem v7991 : checked 12 7991 = true := join 12 7991 (by decide +kernel) v15982 v15983
theorem v3995 : checked 11 3995 = true := join 11 3995 (by decide +kernel) v7990 v7991
theorem v1997 : checked 10 1997 = true := join 10 1997 (by decide +kernel) v3994 v3995
theorem v998 : checked 9 998 = true := join 9 998 (by decide +kernel) v1996 v1997
theorem v3996 : checked 11 3996 = true := by decide +kernel
theorem v7994 : checked 12 7994 = true := by decide +kernel
theorem v15990 : checked 13 15990 = true := by decide +kernel
theorem v31982 : checked 14 31982 = true := by decide +kernel
theorem v63966 : checked 15 63966 = true := by decide +kernel
theorem v127934 : checked 16 127934 = true := by decide +kernel
theorem v255870 : checked 17 255870 = true := by decide +kernel
theorem v255871 : checked 17 255871 = true := by decide +kernel
theorem v127935 : checked 16 127935 = true := join 16 127935 (by decide +kernel) v255870 v255871
theorem v63967 : checked 15 63967 = true := join 15 63967 (by decide +kernel) v127934 v127935
theorem v31983 : checked 14 31983 = true := join 14 31983 (by decide +kernel) v63966 v63967
theorem v15991 : checked 13 15991 = true := join 13 15991 (by decide +kernel) v31982 v31983
theorem v7995 : checked 12 7995 = true := join 12 7995 (by decide +kernel) v15990 v15991
theorem v3997 : checked 11 3997 = true := join 11 3997 (by decide +kernel) v7994 v7995
theorem v1998 : checked 10 1998 = true := join 10 1998 (by decide +kernel) v3996 v3997
theorem v7996 : checked 12 7996 = true := by decide +kernel
theorem v15994 : checked 13 15994 = true := by decide +kernel
theorem v31990 : checked 14 31990 = true := by decide +kernel
theorem v63982 : checked 15 63982 = true := by decide +kernel
theorem v127966 : checked 16 127966 = true := by decide +kernel
theorem v255934 : checked 17 255934 = true := by decide +kernel
theorem v255935 : checked 17 255935 = true := by decide +kernel
theorem v127967 : checked 16 127967 = true := join 16 127967 (by decide +kernel) v255934 v255935
theorem v63983 : checked 15 63983 = true := join 15 63983 (by decide +kernel) v127966 v127967
theorem v31991 : checked 14 31991 = true := join 14 31991 (by decide +kernel) v63982 v63983
theorem v15995 : checked 13 15995 = true := join 13 15995 (by decide +kernel) v31990 v31991
theorem v7997 : checked 12 7997 = true := join 12 7997 (by decide +kernel) v15994 v15995
theorem v3998 : checked 11 3998 = true := join 11 3998 (by decide +kernel) v7996 v7997
theorem v15996 : checked 13 15996 = true := by decide +kernel
theorem v31994 : checked 14 31994 = true := by decide +kernel
theorem v63990 : checked 15 63990 = true := by decide +kernel
theorem v127982 : checked 16 127982 = true := by decide +kernel
theorem v255966 : checked 17 255966 = true := by decide +kernel
theorem v255967 : checked 17 255967 = true := by decide +kernel
theorem v127983 : checked 16 127983 = true := join 16 127983 (by decide +kernel) v255966 v255967
theorem v63991 : checked 15 63991 = true := join 15 63991 (by decide +kernel) v127982 v127983
theorem v31995 : checked 14 31995 = true := join 14 31995 (by decide +kernel) v63990 v63991
theorem v15997 : checked 13 15997 = true := join 13 15997 (by decide +kernel) v31994 v31995
theorem v7998 : checked 12 7998 = true := join 12 7998 (by decide +kernel) v15996 v15997
theorem v31996 : checked 14 31996 = true := by decide +kernel
theorem v63994 : checked 15 63994 = true := by decide +kernel
theorem v127990 : checked 16 127990 = true := by decide +kernel
theorem v255982 : checked 17 255982 = true := by decide +kernel
theorem v255983 : checked 17 255983 = true := by decide +kernel
theorem v127991 : checked 16 127991 = true := join 16 127991 (by decide +kernel) v255982 v255983
theorem v63995 : checked 15 63995 = true := join 15 63995 (by decide +kernel) v127990 v127991
theorem v31997 : checked 14 31997 = true := join 14 31997 (by decide +kernel) v63994 v63995
theorem v15998 : checked 13 15998 = true := join 13 15998 (by decide +kernel) v31996 v31997
theorem v63996 : checked 15 63996 = true := by decide +kernel
theorem v127994 : checked 16 127994 = true := by decide +kernel
theorem v255990 : checked 17 255990 = true := by decide +kernel
theorem v511982 : checked 18 511982 = true := by decide +kernel
theorem v511983 : checked 18 511983 = true := by decide +kernel
theorem v255991 : checked 17 255991 = true := join 17 255991 (by decide +kernel) v511982 v511983
theorem v127995 : checked 16 127995 = true := join 16 127995 (by decide +kernel) v255990 v255991
theorem v63997 : checked 15 63997 = true := join 15 63997 (by decide +kernel) v127994 v127995
theorem v31998 : checked 14 31998 = true := join 14 31998 (by decide +kernel) v63996 v63997
theorem v127996 : checked 16 127996 = true := by decide +kernel
theorem v127997 : checked 16 127997 = true := by decide +kernel
theorem v63998 : checked 15 63998 = true := join 15 63998 (by decide +kernel) v127996 v127997
theorem v255996 : checked 17 255996 = true := by decide +kernel
theorem v511994 : checked 18 511994 = true := by decide +kernel
theorem v1023990 : checked 19 1023990 = true := by decide +kernel
theorem v2047982 : checked 20 2047982 = true := by decide +kernel
theorem v4095966 : checked 21 4095966 = true := by decide +kernel
theorem v8191934 : checked 22 8191934 = true := by decide +kernel
theorem v16383870 : checked 23 16383870 = true := by decide +kernel
theorem v16383871 : checked 23 16383871 = true := by decide +kernel
theorem v8191935 : checked 22 8191935 = true := join 22 8191935 (by decide +kernel) v16383870 v16383871
theorem v4095967 : checked 21 4095967 = true := join 21 4095967 (by decide +kernel) v8191934 v8191935
theorem v2047983 : checked 20 2047983 = true := join 20 2047983 (by decide +kernel) v4095966 v4095967
theorem v1023991 : checked 19 1023991 = true := join 19 1023991 (by decide +kernel) v2047982 v2047983
theorem v511995 : checked 18 511995 = true := join 18 511995 (by decide +kernel) v1023990 v1023991
theorem v255997 : checked 17 255997 = true := join 17 255997 (by decide +kernel) v511994 v511995
theorem v127998 : checked 16 127998 = true := join 16 127998 (by decide +kernel) v255996 v255997
theorem v511996 : checked 18 511996 = true := by decide +kernel
theorem v511997 : checked 18 511997 = true := by decide +kernel
theorem v255998 : checked 17 255998 = true := join 17 255998 (by decide +kernel) v511996 v511997
theorem v511998 : checked 18 511998 = true := by decide +kernel
theorem v1023998 : checked 19 1023998 = true := by decide +kernel
theorem v2047998 : checked 20 2047998 = true := by decide +kernel
theorem v4095998 : checked 21 4095998 = true := by decide +kernel
theorem v8191998 : checked 22 8191998 = true := by decide +kernel
theorem v16383998 : checked 23 16383998 = true := by decide +kernel
theorem v32767998 : checked 24 32767998 = true := by decide +kernel
theorem v65535998 : checked 25 65535998 = true := by decide +kernel
theorem v131071998 : checked 26 131071998 = true := by decide +kernel
theorem v262143998 : checked 27 262143998 = true := by decide +kernel
theorem v524287998 : checked 28 524287998 = true := by decide +kernel
theorem v1048575998 : checked 29 1048575998 = true := by decide +kernel
theorem v2097151998 : checked 30 2097151998 = true := by decide +kernel
theorem v4194303998 : checked 31 4194303998 = true := by decide +kernel
theorem v8388607998 : checked 32 8388607998 = true := by decide +kernel
theorem v16777215998 : checked 33 16777215998 = true := by decide +kernel
theorem v33554431998 : checked 34 33554431998 = true := by decide +kernel
theorem v67108863998 : checked 35 67108863998 = true := by decide +kernel
theorem v134217727998 : checked 36 134217727998 = true := by decide +kernel
theorem v268435455998 : checked 37 268435455998 = true := by decide +kernel
theorem v536870911998 : checked 38 536870911998 = true := by decide +kernel
theorem v1073741823998 : checked 39 1073741823998 = true := by decide +kernel
theorem v2147483647998 : checked 40 2147483647998 = true := by decide +kernel
theorem v4294967295998 : checked 41 4294967295998 = true := by decide +kernel
theorem v8589934591998 : checked 42 8589934591998 = true := by decide +kernel
theorem v17179869183998 : checked 43 17179869183998 = true := by decide +kernel
theorem v34359738367998 : checked 44 34359738367998 = true := by decide +kernel
theorem v68719476735998 : checked 45 68719476735998 = true := by decide +kernel
theorem v68719476735999 : checked 45 68719476735999 = true := by decide +kernel
theorem v34359738367999 : checked 44 34359738367999 = true := join 44 34359738367999 (by decide +kernel) v68719476735998 v68719476735999
theorem v17179869183999 : checked 43 17179869183999 = true := join 43 17179869183999 (by decide +kernel) v34359738367998 v34359738367999
theorem v8589934591999 : checked 42 8589934591999 = true := join 42 8589934591999 (by decide +kernel) v17179869183998 v17179869183999
theorem v4294967295999 : checked 41 4294967295999 = true := join 41 4294967295999 (by decide +kernel) v8589934591998 v8589934591999
theorem v2147483647999 : checked 40 2147483647999 = true := join 40 2147483647999 (by decide +kernel) v4294967295998 v4294967295999
theorem v1073741823999 : checked 39 1073741823999 = true := join 39 1073741823999 (by decide +kernel) v2147483647998 v2147483647999
theorem v536870911999 : checked 38 536870911999 = true := join 38 536870911999 (by decide +kernel) v1073741823998 v1073741823999
theorem v268435455999 : checked 37 268435455999 = true := join 37 268435455999 (by decide +kernel) v536870911998 v536870911999
theorem v134217727999 : checked 36 134217727999 = true := join 36 134217727999 (by decide +kernel) v268435455998 v268435455999
theorem v67108863999 : checked 35 67108863999 = true := join 35 67108863999 (by decide +kernel) v134217727998 v134217727999
theorem v33554431999 : checked 34 33554431999 = true := join 34 33554431999 (by decide +kernel) v67108863998 v67108863999
theorem v16777215999 : checked 33 16777215999 = true := join 33 16777215999 (by decide +kernel) v33554431998 v33554431999
theorem v8388607999 : checked 32 8388607999 = true := join 32 8388607999 (by decide +kernel) v16777215998 v16777215999
theorem v4194303999 : checked 31 4194303999 = true := join 31 4194303999 (by decide +kernel) v8388607998 v8388607999
theorem v2097151999 : checked 30 2097151999 = true := join 30 2097151999 (by decide +kernel) v4194303998 v4194303999
theorem v1048575999 : checked 29 1048575999 = true := join 29 1048575999 (by decide +kernel) v2097151998 v2097151999
theorem v524287999 : checked 28 524287999 = true := join 28 524287999 (by decide +kernel) v1048575998 v1048575999
theorem v262143999 : checked 27 262143999 = true := join 27 262143999 (by decide +kernel) v524287998 v524287999
theorem v131071999 : checked 26 131071999 = true := join 26 131071999 (by decide +kernel) v262143998 v262143999
theorem v65535999 : checked 25 65535999 = true := join 25 65535999 (by decide +kernel) v131071998 v131071999
theorem v32767999 : checked 24 32767999 = true := join 24 32767999 (by decide +kernel) v65535998 v65535999
theorem v16383999 : checked 23 16383999 = true := join 23 16383999 (by decide +kernel) v32767998 v32767999
theorem v8191999 : checked 22 8191999 = true := join 22 8191999 (by decide +kernel) v16383998 v16383999
theorem v4095999 : checked 21 4095999 = true := join 21 4095999 (by decide +kernel) v8191998 v8191999
theorem v2047999 : checked 20 2047999 = true := join 20 2047999 (by decide +kernel) v4095998 v4095999
theorem v1023999 : checked 19 1023999 = true := join 19 1023999 (by decide +kernel) v2047998 v2047999
theorem v511999 : checked 18 511999 = true := join 18 511999 (by decide +kernel) v1023998 v1023999
theorem v255999 : checked 17 255999 = true := join 17 255999 (by decide +kernel) v511998 v511999
theorem v127999 : checked 16 127999 = true := join 16 127999 (by decide +kernel) v255998 v255999
theorem v63999 : checked 15 63999 = true := join 15 63999 (by decide +kernel) v127998 v127999
theorem v31999 : checked 14 31999 = true := join 14 31999 (by decide +kernel) v63998 v63999
theorem v15999 : checked 13 15999 = true := join 13 15999 (by decide +kernel) v31998 v31999
theorem v7999 : checked 12 7999 = true := join 12 7999 (by decide +kernel) v15998 v15999
theorem v3999 : checked 11 3999 = true := join 11 3999 (by decide +kernel) v7998 v7999
theorem v1999 : checked 10 1999 = true := join 10 1999 (by decide +kernel) v3998 v3999
theorem v999 : checked 9 999 = true := join 9 999 (by decide +kernel) v1998 v1999
theorem v499 : checked 8 499 = true := join 8 499 (by decide +kernel) v998 v999
theorem v249 : checked 7 249 = true := join 7 249 (by decide +kernel) v498 v499
theorem v124 : checked 6 124 = true := join 6 124 (by decide +kernel) v248 v249
theorem v1000 : checked 9 1000 = true := by decide +kernel
theorem v2002 : checked 10 2002 = true := by decide +kernel
theorem v4006 : checked 11 4006 = true := by decide +kernel
theorem v8014 : checked 12 8014 = true := by decide +kernel
theorem v16030 : checked 13 16030 = true := by decide +kernel
theorem v32062 : checked 14 32062 = true := by decide +kernel
theorem v64126 : checked 15 64126 = true := by decide +kernel
theorem v128254 : checked 16 128254 = true := by decide +kernel
theorem v256510 : checked 17 256510 = true := by decide +kernel
theorem v513022 : checked 18 513022 = true := by decide +kernel
theorem v1026046 : checked 19 1026046 = true := by decide +kernel
theorem v2052094 : checked 20 2052094 = true := by decide +kernel
theorem v4104190 : checked 21 4104190 = true := by decide +kernel
theorem v8208382 : checked 22 8208382 = true := by decide +kernel
theorem v16416766 : checked 23 16416766 = true := by decide +kernel
theorem v32833534 : checked 24 32833534 = true := by decide +kernel
theorem v65667070 : checked 25 65667070 = true := by decide +kernel
theorem v131334142 : checked 26 131334142 = true := by decide +kernel
theorem v262668286 : checked 27 262668286 = true := by decide +kernel
theorem v525336574 : checked 28 525336574 = true := by decide +kernel
theorem v1050673150 : checked 29 1050673150 = true := by decide +kernel
theorem v2101346302 : checked 30 2101346302 = true := by decide +kernel
theorem v4202692606 : checked 31 4202692606 = true := by decide +kernel
theorem v4202692607 : checked 31 4202692607 = true := by decide +kernel
theorem v2101346303 : checked 30 2101346303 = true := join 30 2101346303 (by decide +kernel) v4202692606 v4202692607
theorem v1050673151 : checked 29 1050673151 = true := join 29 1050673151 (by decide +kernel) v2101346302 v2101346303
theorem v525336575 : checked 28 525336575 = true := join 28 525336575 (by decide +kernel) v1050673150 v1050673151
theorem v262668287 : checked 27 262668287 = true := join 27 262668287 (by decide +kernel) v525336574 v525336575
theorem v131334143 : checked 26 131334143 = true := join 26 131334143 (by decide +kernel) v262668286 v262668287
theorem v65667071 : checked 25 65667071 = true := join 25 65667071 (by decide +kernel) v131334142 v131334143
theorem v32833535 : checked 24 32833535 = true := join 24 32833535 (by decide +kernel) v65667070 v65667071
theorem v16416767 : checked 23 16416767 = true := join 23 16416767 (by decide +kernel) v32833534 v32833535
theorem v8208383 : checked 22 8208383 = true := join 22 8208383 (by decide +kernel) v16416766 v16416767
theorem v4104191 : checked 21 4104191 = true := join 21 4104191 (by decide +kernel) v8208382 v8208383
theorem v2052095 : checked 20 2052095 = true := join 20 2052095 (by decide +kernel) v4104190 v4104191
theorem v1026047 : checked 19 1026047 = true := join 19 1026047 (by decide +kernel) v2052094 v2052095
theorem v513023 : checked 18 513023 = true := join 18 513023 (by decide +kernel) v1026046 v1026047
theorem v256511 : checked 17 256511 = true := join 17 256511 (by decide +kernel) v513022 v513023
theorem v128255 : checked 16 128255 = true := join 16 128255 (by decide +kernel) v256510 v256511
theorem v64127 : checked 15 64127 = true := join 15 64127 (by decide +kernel) v128254 v128255
theorem v32063 : checked 14 32063 = true := join 14 32063 (by decide +kernel) v64126 v64127
theorem v16031 : checked 13 16031 = true := join 13 16031 (by decide +kernel) v32062 v32063
theorem v8015 : checked 12 8015 = true := join 12 8015 (by decide +kernel) v16030 v16031
theorem v4007 : checked 11 4007 = true := join 11 4007 (by decide +kernel) v8014 v8015
theorem v2003 : checked 10 2003 = true := join 10 2003 (by decide +kernel) v4006 v4007
theorem v1001 : checked 9 1001 = true := join 9 1001 (by decide +kernel) v2002 v2003
theorem v500 : checked 8 500 = true := join 8 500 (by decide +kernel) v1000 v1001

end Erdos789

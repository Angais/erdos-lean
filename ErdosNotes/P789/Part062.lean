import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v122872 : checked 16 122872 = true := by decide +kernel
theorem v245746 : checked 17 245746 = true := by decide +kernel
theorem v491494 : checked 18 491494 = true := by decide +kernel
theorem v982990 : checked 19 982990 = true := by decide +kernel
theorem v1965982 : checked 20 1965982 = true := by decide +kernel
theorem v1965983 : checked 20 1965983 = true := by decide +kernel
theorem v982991 : checked 19 982991 = true := join 19 982991 (by decide +kernel) v1965982 v1965983
theorem v491495 : checked 18 491495 = true := join 18 491495 (by decide +kernel) v982990 v982991
theorem v245747 : checked 17 245747 = true := join 17 245747 (by decide +kernel) v491494 v491495
theorem v122873 : checked 16 122873 = true := join 16 122873 (by decide +kernel) v245746 v245747
theorem v61436 : checked 15 61436 = true := join 15 61436 (by decide +kernel) v122872 v122873
theorem v245748 : checked 17 245748 = true := by decide +kernel
theorem v491498 : checked 18 491498 = true := by decide +kernel
theorem v982998 : checked 19 982998 = true := by decide +kernel
theorem v1965998 : checked 20 1965998 = true := by decide +kernel
theorem v3931998 : checked 21 3931998 = true := by decide +kernel
theorem v7863998 : checked 22 7863998 = true := by decide +kernel
theorem v7863999 : checked 22 7863999 = true := by decide +kernel
theorem v3931999 : checked 21 3931999 = true := join 21 3931999 (by decide +kernel) v7863998 v7863999
theorem v1965999 : checked 20 1965999 = true := join 20 1965999 (by decide +kernel) v3931998 v3931999
theorem v982999 : checked 19 982999 = true := join 19 982999 (by decide +kernel) v1965998 v1965999
theorem v491499 : checked 18 491499 = true := join 18 491499 (by decide +kernel) v982998 v982999
theorem v245749 : checked 17 245749 = true := join 17 245749 (by decide +kernel) v491498 v491499
theorem v122874 : checked 16 122874 = true := join 16 122874 (by decide +kernel) v245748 v245749
theorem v491500 : checked 18 491500 = true := by decide +kernel
theorem v983002 : checked 19 983002 = true := by decide +kernel
theorem v1966006 : checked 20 1966006 = true := by decide +kernel
theorem v3932014 : checked 21 3932014 = true := by decide +kernel
theorem v7864030 : checked 22 7864030 = true := by decide +kernel
theorem v15728062 : checked 23 15728062 = true := by decide +kernel
theorem v31456126 : checked 24 31456126 = true := by decide +kernel
theorem v31456127 : checked 24 31456127 = true := by decide +kernel
theorem v15728063 : checked 23 15728063 = true := join 23 15728063 (by decide +kernel) v31456126 v31456127
theorem v7864031 : checked 22 7864031 = true := join 22 7864031 (by decide +kernel) v15728062 v15728063
theorem v3932015 : checked 21 3932015 = true := join 21 3932015 (by decide +kernel) v7864030 v7864031
theorem v1966007 : checked 20 1966007 = true := join 20 1966007 (by decide +kernel) v3932014 v3932015
theorem v983003 : checked 19 983003 = true := join 19 983003 (by decide +kernel) v1966006 v1966007
theorem v491501 : checked 18 491501 = true := join 18 491501 (by decide +kernel) v983002 v983003
theorem v245750 : checked 17 245750 = true := join 17 245750 (by decide +kernel) v491500 v491501
theorem v983004 : checked 19 983004 = true := by decide +kernel
theorem v1966010 : checked 20 1966010 = true := by decide +kernel
theorem v3932022 : checked 21 3932022 = true := by decide +kernel
theorem v3932023 : checked 21 3932023 = true := by decide +kernel
theorem v1966011 : checked 20 1966011 = true := join 20 1966011 (by decide +kernel) v3932022 v3932023
theorem v983005 : checked 19 983005 = true := join 19 983005 (by decide +kernel) v1966010 v1966011
theorem v491502 : checked 18 491502 = true := join 18 491502 (by decide +kernel) v983004 v983005
theorem v1966012 : checked 20 1966012 = true := by decide +kernel
theorem v3932026 : checked 21 3932026 = true := by decide +kernel
theorem v7864054 : checked 22 7864054 = true := by decide +kernel
theorem v15728110 : checked 23 15728110 = true := by decide +kernel
theorem v15728111 : checked 23 15728111 = true := by decide +kernel
theorem v7864055 : checked 22 7864055 = true := join 22 7864055 (by decide +kernel) v15728110 v15728111
theorem v3932027 : checked 21 3932027 = true := join 21 3932027 (by decide +kernel) v7864054 v7864055
theorem v1966013 : checked 20 1966013 = true := join 20 1966013 (by decide +kernel) v3932026 v3932027
theorem v983006 : checked 19 983006 = true := join 19 983006 (by decide +kernel) v1966012 v1966013
theorem v3932028 : checked 21 3932028 = true := by decide +kernel
theorem v3932029 : checked 21 3932029 = true := by decide +kernel
theorem v1966014 : checked 20 1966014 = true := join 20 1966014 (by decide +kernel) v3932028 v3932029
theorem v3932030 : checked 21 3932030 = true := by decide +kernel
theorem v7864062 : checked 22 7864062 = true := by decide +kernel
theorem v31456252 : checked 24 31456252 = true := by decide +kernel
theorem v62912506 : checked 25 62912506 = true := by decide +kernel
theorem v125825014 : checked 26 125825014 = true := by decide +kernel
theorem v251650030 : checked 27 251650030 = true := by decide +kernel
theorem v503300062 : checked 28 503300062 = true := by decide +kernel
theorem v1006600126 : checked 29 1006600126 = true := by decide +kernel
theorem v1006600127 : checked 29 1006600127 = true := by decide +kernel
theorem v503300063 : checked 28 503300063 = true := join 28 503300063 (by decide +kernel) v1006600126 v1006600127
theorem v251650031 : checked 27 251650031 = true := join 27 251650031 (by decide +kernel) v503300062 v503300063
theorem v125825015 : checked 26 125825015 = true := join 26 125825015 (by decide +kernel) v251650030 v251650031
theorem v62912507 : checked 25 62912507 = true := join 25 62912507 (by decide +kernel) v125825014 v125825015
theorem v31456253 : checked 24 31456253 = true := join 24 31456253 (by decide +kernel) v62912506 v62912507
theorem v15728126 : checked 23 15728126 = true := join 23 15728126 (by decide +kernel) v31456252 v31456253
theorem v31456254 : checked 24 31456254 = true := by decide +kernel
theorem v125825020 : checked 26 125825020 = true := by decide +kernel
theorem v251650042 : checked 27 251650042 = true := by decide +kernel
theorem v503300086 : checked 28 503300086 = true := by decide +kernel
theorem v1006600174 : checked 29 1006600174 = true := by decide +kernel
theorem v2013200350 : checked 30 2013200350 = true := by decide +kernel
theorem v2013200351 : checked 30 2013200351 = true := by decide +kernel
theorem v1006600175 : checked 29 1006600175 = true := join 29 1006600175 (by decide +kernel) v2013200350 v2013200351
theorem v503300087 : checked 28 503300087 = true := join 28 503300087 (by decide +kernel) v1006600174 v1006600175
theorem v251650043 : checked 27 251650043 = true := join 27 251650043 (by decide +kernel) v503300086 v503300087
theorem v125825021 : checked 26 125825021 = true := join 26 125825021 (by decide +kernel) v251650042 v251650043
theorem v62912510 : checked 25 62912510 = true := join 25 62912510 (by decide +kernel) v125825020 v125825021
theorem v125825022 : checked 26 125825022 = true := by decide +kernel
theorem v251650046 : checked 27 251650046 = true := by decide +kernel
theorem v503300094 : checked 28 503300094 = true := by decide +kernel
theorem v1006600190 : checked 29 1006600190 = true := by decide +kernel
theorem v2013200382 : checked 30 2013200382 = true := by decide +kernel
theorem v4026400766 : checked 31 4026400766 = true := by decide +kernel
theorem v8052801534 : checked 32 8052801534 = true := by decide +kernel
theorem v16105603070 : checked 33 16105603070 = true := by decide +kernel
theorem v32211206142 : checked 34 32211206142 = true := by decide +kernel
theorem v64422412286 : checked 35 64422412286 = true := by decide +kernel
theorem v128844824574 : checked 36 128844824574 = true := by decide +kernel
theorem v257689649150 : checked 37 257689649150 = true := by decide +kernel
theorem v515379298302 : checked 38 515379298302 = true := by decide +kernel
theorem v1030758596606 : checked 39 1030758596606 = true := by decide +kernel
theorem v2061517193214 : checked 40 2061517193214 = true := by decide +kernel
theorem v4123034386430 : checked 41 4123034386430 = true := by decide +kernel
theorem v8246068772862 : checked 42 8246068772862 = true := by decide +kernel
theorem v16492137545726 : checked 43 16492137545726 = true := by decide +kernel
theorem v32984275091454 : checked 44 32984275091454 = true := by decide +kernel
theorem v65968550182910 : checked 45 65968550182910 = true := by decide +kernel
theorem v65968550182911 : checked 45 65968550182911 = true := by decide +kernel
theorem v32984275091455 : checked 44 32984275091455 = true := join 44 32984275091455 (by decide +kernel) v65968550182910 v65968550182911
theorem v16492137545727 : checked 43 16492137545727 = true := join 43 16492137545727 (by decide +kernel) v32984275091454 v32984275091455
theorem v8246068772863 : checked 42 8246068772863 = true := join 42 8246068772863 (by decide +kernel) v16492137545726 v16492137545727
theorem v4123034386431 : checked 41 4123034386431 = true := join 41 4123034386431 (by decide +kernel) v8246068772862 v8246068772863
theorem v2061517193215 : checked 40 2061517193215 = true := join 40 2061517193215 (by decide +kernel) v4123034386430 v4123034386431
theorem v1030758596607 : checked 39 1030758596607 = true := join 39 1030758596607 (by decide +kernel) v2061517193214 v2061517193215
theorem v515379298303 : checked 38 515379298303 = true := join 38 515379298303 (by decide +kernel) v1030758596606 v1030758596607
theorem v257689649151 : checked 37 257689649151 = true := join 37 257689649151 (by decide +kernel) v515379298302 v515379298303
theorem v128844824575 : checked 36 128844824575 = true := join 36 128844824575 (by decide +kernel) v257689649150 v257689649151
theorem v64422412287 : checked 35 64422412287 = true := join 35 64422412287 (by decide +kernel) v128844824574 v128844824575
theorem v32211206143 : checked 34 32211206143 = true := join 34 32211206143 (by decide +kernel) v64422412286 v64422412287
theorem v16105603071 : checked 33 16105603071 = true := join 33 16105603071 (by decide +kernel) v32211206142 v32211206143
theorem v8052801535 : checked 32 8052801535 = true := join 32 8052801535 (by decide +kernel) v16105603070 v16105603071
theorem v4026400767 : checked 31 4026400767 = true := join 31 4026400767 (by decide +kernel) v8052801534 v8052801535
theorem v2013200383 : checked 30 2013200383 = true := join 30 2013200383 (by decide +kernel) v4026400766 v4026400767
theorem v1006600191 : checked 29 1006600191 = true := join 29 1006600191 (by decide +kernel) v2013200382 v2013200383
theorem v503300095 : checked 28 503300095 = true := join 28 503300095 (by decide +kernel) v1006600190 v1006600191
theorem v251650047 : checked 27 251650047 = true := join 27 251650047 (by decide +kernel) v503300094 v503300095
theorem v125825023 : checked 26 125825023 = true := join 26 125825023 (by decide +kernel) v251650046 v251650047
theorem v62912511 : checked 25 62912511 = true := join 25 62912511 (by decide +kernel) v125825022 v125825023
theorem v31456255 : checked 24 31456255 = true := join 24 31456255 (by decide +kernel) v62912510 v62912511
theorem v15728127 : checked 23 15728127 = true := join 23 15728127 (by decide +kernel) v31456254 v31456255
theorem v7864063 : checked 22 7864063 = true := join 22 7864063 (by decide +kernel) v15728126 v15728127
theorem v3932031 : checked 21 3932031 = true := join 21 3932031 (by decide +kernel) v7864062 v7864063
theorem v1966015 : checked 20 1966015 = true := join 20 1966015 (by decide +kernel) v3932030 v3932031
theorem v983007 : checked 19 983007 = true := join 19 983007 (by decide +kernel) v1966014 v1966015
theorem v491503 : checked 18 491503 = true := join 18 491503 (by decide +kernel) v983006 v983007
theorem v245751 : checked 17 245751 = true := join 17 245751 (by decide +kernel) v491502 v491503
theorem v122875 : checked 16 122875 = true := join 16 122875 (by decide +kernel) v245750 v245751
theorem v61437 : checked 15 61437 = true := join 15 61437 (by decide +kernel) v122874 v122875
theorem v30718 : checked 14 30718 = true := join 14 30718 (by decide +kernel) v61436 v61437
theorem v245752 : checked 17 245752 = true := by decide +kernel
theorem v245753 : checked 17 245753 = true := by decide +kernel
theorem v122876 : checked 16 122876 = true := join 16 122876 (by decide +kernel) v245752 v245753
theorem v491508 : checked 18 491508 = true := by decide +kernel
theorem v983018 : checked 19 983018 = true := by decide +kernel
theorem v1966038 : checked 20 1966038 = true := by decide +kernel
theorem v3932078 : checked 21 3932078 = true := by decide +kernel
theorem v3932079 : checked 21 3932079 = true := by decide +kernel
theorem v1966039 : checked 20 1966039 = true := join 20 1966039 (by decide +kernel) v3932078 v3932079
theorem v983019 : checked 19 983019 = true := join 19 983019 (by decide +kernel) v1966038 v1966039
theorem v491509 : checked 18 491509 = true := join 18 491509 (by decide +kernel) v983018 v983019
theorem v245754 : checked 17 245754 = true := join 17 245754 (by decide +kernel) v491508 v491509
theorem v491510 : checked 18 491510 = true := by decide +kernel
theorem v983022 : checked 19 983022 = true := by decide +kernel
theorem v1966046 : checked 20 1966046 = true := by decide +kernel
theorem v3932094 : checked 21 3932094 = true := by decide +kernel
theorem v7864190 : checked 22 7864190 = true := by decide +kernel
theorem v15728382 : checked 23 15728382 = true := by decide +kernel
theorem v31456766 : checked 24 31456766 = true := by decide +kernel
theorem v62913534 : checked 25 62913534 = true := by decide +kernel
theorem v125827070 : checked 26 125827070 = true := by decide +kernel
theorem v251654142 : checked 27 251654142 = true := by decide +kernel
theorem v503308286 : checked 28 503308286 = true := by decide +kernel
theorem v1006616574 : checked 29 1006616574 = true := by decide +kernel
theorem v2013233150 : checked 30 2013233150 = true := by decide +kernel
theorem v4026466302 : checked 31 4026466302 = true := by decide +kernel
theorem v8052932606 : checked 32 8052932606 = true := by decide +kernel
theorem v16105865214 : checked 33 16105865214 = true := by decide +kernel
theorem v32211730430 : checked 34 32211730430 = true := by decide +kernel
theorem v64423460862 : checked 35 64423460862 = true := by decide +kernel
theorem v128846921726 : checked 36 128846921726 = true := by decide +kernel
theorem v257693843454 : checked 37 257693843454 = true := by decide +kernel
theorem v515387686910 : checked 38 515387686910 = true := by decide +kernel
theorem v1030775373822 : checked 39 1030775373822 = true := by decide +kernel
theorem v2061550747646 : checked 40 2061550747646 = true := by decide +kernel
theorem v4123101495294 : checked 41 4123101495294 = true := by decide +kernel
theorem v8246202990590 : checked 42 8246202990590 = true := by decide +kernel
theorem v16492405981182 : checked 43 16492405981182 = true := by decide +kernel
theorem v32984811962366 : checked 44 32984811962366 = true := by decide +kernel
theorem v32984811962367 : checked 44 32984811962367 = true := by decide +kernel
theorem v16492405981183 : checked 43 16492405981183 = true := join 43 16492405981183 (by decide +kernel) v32984811962366 v32984811962367
theorem v8246202990591 : checked 42 8246202990591 = true := join 42 8246202990591 (by decide +kernel) v16492405981182 v16492405981183
theorem v4123101495295 : checked 41 4123101495295 = true := join 41 4123101495295 (by decide +kernel) v8246202990590 v8246202990591
theorem v2061550747647 : checked 40 2061550747647 = true := join 40 2061550747647 (by decide +kernel) v4123101495294 v4123101495295
theorem v1030775373823 : checked 39 1030775373823 = true := join 39 1030775373823 (by decide +kernel) v2061550747646 v2061550747647
theorem v515387686911 : checked 38 515387686911 = true := join 38 515387686911 (by decide +kernel) v1030775373822 v1030775373823
theorem v257693843455 : checked 37 257693843455 = true := join 37 257693843455 (by decide +kernel) v515387686910 v515387686911
theorem v128846921727 : checked 36 128846921727 = true := join 36 128846921727 (by decide +kernel) v257693843454 v257693843455
theorem v64423460863 : checked 35 64423460863 = true := join 35 64423460863 (by decide +kernel) v128846921726 v128846921727
theorem v32211730431 : checked 34 32211730431 = true := join 34 32211730431 (by decide +kernel) v64423460862 v64423460863
theorem v16105865215 : checked 33 16105865215 = true := join 33 16105865215 (by decide +kernel) v32211730430 v32211730431
theorem v8052932607 : checked 32 8052932607 = true := join 32 8052932607 (by decide +kernel) v16105865214 v16105865215
theorem v4026466303 : checked 31 4026466303 = true := join 31 4026466303 (by decide +kernel) v8052932606 v8052932607
theorem v2013233151 : checked 30 2013233151 = true := join 30 2013233151 (by decide +kernel) v4026466302 v4026466303
theorem v1006616575 : checked 29 1006616575 = true := join 29 1006616575 (by decide +kernel) v2013233150 v2013233151
theorem v503308287 : checked 28 503308287 = true := join 28 503308287 (by decide +kernel) v1006616574 v1006616575
theorem v251654143 : checked 27 251654143 = true := join 27 251654143 (by decide +kernel) v503308286 v503308287
theorem v125827071 : checked 26 125827071 = true := join 26 125827071 (by decide +kernel) v251654142 v251654143
theorem v62913535 : checked 25 62913535 = true := join 25 62913535 (by decide +kernel) v125827070 v125827071
theorem v31456767 : checked 24 31456767 = true := join 24 31456767 (by decide +kernel) v62913534 v62913535
theorem v15728383 : checked 23 15728383 = true := join 23 15728383 (by decide +kernel) v31456766 v31456767
theorem v7864191 : checked 22 7864191 = true := join 22 7864191 (by decide +kernel) v15728382 v15728383
theorem v3932095 : checked 21 3932095 = true := join 21 3932095 (by decide +kernel) v7864190 v7864191
theorem v1966047 : checked 20 1966047 = true := join 20 1966047 (by decide +kernel) v3932094 v3932095
theorem v983023 : checked 19 983023 = true := join 19 983023 (by decide +kernel) v1966046 v1966047
theorem v491511 : checked 18 491511 = true := join 18 491511 (by decide +kernel) v983022 v983023
theorem v245755 : checked 17 245755 = true := join 17 245755 (by decide +kernel) v491510 v491511
theorem v122877 : checked 16 122877 = true := join 16 122877 (by decide +kernel) v245754 v245755
theorem v61438 : checked 15 61438 = true := join 15 61438 (by decide +kernel) v122876 v122877

end Erdos789

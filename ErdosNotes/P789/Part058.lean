import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v7672 : checked 12 7672 = true := by decide +kernel
theorem v15346 : checked 13 15346 = true := by decide +kernel
theorem v30694 : checked 14 30694 = true := by decide +kernel
theorem v61390 : checked 15 61390 = true := by decide +kernel
theorem v122782 : checked 16 122782 = true := by decide +kernel
theorem v245566 : checked 17 245566 = true := by decide +kernel
theorem v491134 : checked 18 491134 = true := by decide +kernel
theorem v982270 : checked 19 982270 = true := by decide +kernel
theorem v1964542 : checked 20 1964542 = true := by decide +kernel
theorem v3929086 : checked 21 3929086 = true := by decide +kernel
theorem v7858174 : checked 22 7858174 = true := by decide +kernel
theorem v15716350 : checked 23 15716350 = true := by decide +kernel
theorem v31432702 : checked 24 31432702 = true := by decide +kernel
theorem v62865406 : checked 25 62865406 = true := by decide +kernel
theorem v62865407 : checked 25 62865407 = true := by decide +kernel
theorem v31432703 : checked 24 31432703 = true := join 24 31432703 (by decide +kernel) v62865406 v62865407
theorem v15716351 : checked 23 15716351 = true := join 23 15716351 (by decide +kernel) v31432702 v31432703
theorem v7858175 : checked 22 7858175 = true := join 22 7858175 (by decide +kernel) v15716350 v15716351
theorem v3929087 : checked 21 3929087 = true := join 21 3929087 (by decide +kernel) v7858174 v7858175
theorem v1964543 : checked 20 1964543 = true := join 20 1964543 (by decide +kernel) v3929086 v3929087
theorem v982271 : checked 19 982271 = true := join 19 982271 (by decide +kernel) v1964542 v1964543
theorem v491135 : checked 18 491135 = true := join 18 491135 (by decide +kernel) v982270 v982271
theorem v245567 : checked 17 245567 = true := join 17 245567 (by decide +kernel) v491134 v491135
theorem v122783 : checked 16 122783 = true := join 16 122783 (by decide +kernel) v245566 v245567
theorem v61391 : checked 15 61391 = true := join 15 61391 (by decide +kernel) v122782 v122783
theorem v30695 : checked 14 30695 = true := join 14 30695 (by decide +kernel) v61390 v61391
theorem v15347 : checked 13 15347 = true := join 13 15347 (by decide +kernel) v30694 v30695
theorem v7673 : checked 12 7673 = true := join 12 7673 (by decide +kernel) v15346 v15347
theorem v3836 : checked 11 3836 = true := join 11 3836 (by decide +kernel) v7672 v7673
theorem v15348 : checked 13 15348 = true := by decide +kernel
theorem v30698 : checked 14 30698 = true := by decide +kernel
theorem v61398 : checked 15 61398 = true := by decide +kernel
theorem v122798 : checked 16 122798 = true := by decide +kernel
theorem v245598 : checked 17 245598 = true := by decide +kernel
theorem v491198 : checked 18 491198 = true := by decide +kernel
theorem v982398 : checked 19 982398 = true := by decide +kernel
theorem v1964798 : checked 20 1964798 = true := by decide +kernel
theorem v1964799 : checked 20 1964799 = true := by decide +kernel
theorem v982399 : checked 19 982399 = true := join 19 982399 (by decide +kernel) v1964798 v1964799
theorem v491199 : checked 18 491199 = true := join 18 491199 (by decide +kernel) v982398 v982399
theorem v245599 : checked 17 245599 = true := join 17 245599 (by decide +kernel) v491198 v491199
theorem v122799 : checked 16 122799 = true := join 16 122799 (by decide +kernel) v245598 v245599
theorem v61399 : checked 15 61399 = true := join 15 61399 (by decide +kernel) v122798 v122799
theorem v30699 : checked 14 30699 = true := join 14 30699 (by decide +kernel) v61398 v61399
theorem v15349 : checked 13 15349 = true := join 13 15349 (by decide +kernel) v30698 v30699
theorem v7674 : checked 12 7674 = true := join 12 7674 (by decide +kernel) v15348 v15349
theorem v30700 : checked 14 30700 = true := by decide +kernel
theorem v61402 : checked 15 61402 = true := by decide +kernel
theorem v122806 : checked 16 122806 = true := by decide +kernel
theorem v245614 : checked 17 245614 = true := by decide +kernel
theorem v491230 : checked 18 491230 = true := by decide +kernel
theorem v982462 : checked 19 982462 = true := by decide +kernel
theorem v1964926 : checked 20 1964926 = true := by decide +kernel
theorem v3929854 : checked 21 3929854 = true := by decide +kernel
theorem v7859710 : checked 22 7859710 = true := by decide +kernel
theorem v15719422 : checked 23 15719422 = true := by decide +kernel
theorem v31438846 : checked 24 31438846 = true := by decide +kernel
theorem v62877694 : checked 25 62877694 = true := by decide +kernel
theorem v125755390 : checked 26 125755390 = true := by decide +kernel
theorem v251510782 : checked 27 251510782 = true := by decide +kernel
theorem v503021566 : checked 28 503021566 = true := by decide +kernel
theorem v1006043134 : checked 29 1006043134 = true := by decide +kernel
theorem v1006043135 : checked 29 1006043135 = true := by decide +kernel
theorem v503021567 : checked 28 503021567 = true := join 28 503021567 (by decide +kernel) v1006043134 v1006043135
theorem v251510783 : checked 27 251510783 = true := join 27 251510783 (by decide +kernel) v503021566 v503021567
theorem v125755391 : checked 26 125755391 = true := join 26 125755391 (by decide +kernel) v251510782 v251510783
theorem v62877695 : checked 25 62877695 = true := join 25 62877695 (by decide +kernel) v125755390 v125755391
theorem v31438847 : checked 24 31438847 = true := join 24 31438847 (by decide +kernel) v62877694 v62877695
theorem v15719423 : checked 23 15719423 = true := join 23 15719423 (by decide +kernel) v31438846 v31438847
theorem v7859711 : checked 22 7859711 = true := join 22 7859711 (by decide +kernel) v15719422 v15719423
theorem v3929855 : checked 21 3929855 = true := join 21 3929855 (by decide +kernel) v7859710 v7859711
theorem v1964927 : checked 20 1964927 = true := join 20 1964927 (by decide +kernel) v3929854 v3929855
theorem v982463 : checked 19 982463 = true := join 19 982463 (by decide +kernel) v1964926 v1964927
theorem v491231 : checked 18 491231 = true := join 18 491231 (by decide +kernel) v982462 v982463
theorem v245615 : checked 17 245615 = true := join 17 245615 (by decide +kernel) v491230 v491231
theorem v122807 : checked 16 122807 = true := join 16 122807 (by decide +kernel) v245614 v245615
theorem v61403 : checked 15 61403 = true := join 15 61403 (by decide +kernel) v122806 v122807
theorem v30701 : checked 14 30701 = true := join 14 30701 (by decide +kernel) v61402 v61403
theorem v15350 : checked 13 15350 = true := join 13 15350 (by decide +kernel) v30700 v30701
theorem v61404 : checked 15 61404 = true := by decide +kernel
theorem v122810 : checked 16 122810 = true := by decide +kernel
theorem v245622 : checked 17 245622 = true := by decide +kernel
theorem v491246 : checked 18 491246 = true := by decide +kernel
theorem v982494 : checked 19 982494 = true := by decide +kernel
theorem v1964990 : checked 20 1964990 = true := by decide +kernel
theorem v3929982 : checked 21 3929982 = true := by decide +kernel
theorem v7859966 : checked 22 7859966 = true := by decide +kernel
theorem v7859967 : checked 22 7859967 = true := by decide +kernel
theorem v3929983 : checked 21 3929983 = true := join 21 3929983 (by decide +kernel) v7859966 v7859967
theorem v1964991 : checked 20 1964991 = true := join 20 1964991 (by decide +kernel) v3929982 v3929983
theorem v982495 : checked 19 982495 = true := join 19 982495 (by decide +kernel) v1964990 v1964991
theorem v491247 : checked 18 491247 = true := join 18 491247 (by decide +kernel) v982494 v982495
theorem v245623 : checked 17 245623 = true := join 17 245623 (by decide +kernel) v491246 v491247
theorem v122811 : checked 16 122811 = true := join 16 122811 (by decide +kernel) v245622 v245623
theorem v61405 : checked 15 61405 = true := join 15 61405 (by decide +kernel) v122810 v122811
theorem v30702 : checked 14 30702 = true := join 14 30702 (by decide +kernel) v61404 v61405
theorem v122812 : checked 16 122812 = true := by decide +kernel
theorem v245626 : checked 17 245626 = true := by decide +kernel
theorem v491254 : checked 18 491254 = true := by decide +kernel
theorem v982510 : checked 19 982510 = true := by decide +kernel
theorem v1965022 : checked 20 1965022 = true := by decide +kernel
theorem v1965023 : checked 20 1965023 = true := by decide +kernel
theorem v982511 : checked 19 982511 = true := join 19 982511 (by decide +kernel) v1965022 v1965023
theorem v491255 : checked 18 491255 = true := join 18 491255 (by decide +kernel) v982510 v982511
theorem v245627 : checked 17 245627 = true := join 17 245627 (by decide +kernel) v491254 v491255
theorem v122813 : checked 16 122813 = true := join 16 122813 (by decide +kernel) v245626 v245627
theorem v61406 : checked 15 61406 = true := join 15 61406 (by decide +kernel) v122812 v122813
theorem v245628 : checked 17 245628 = true := by decide +kernel
theorem v491258 : checked 18 491258 = true := by decide +kernel
theorem v982518 : checked 19 982518 = true := by decide +kernel
theorem v1965038 : checked 20 1965038 = true := by decide +kernel
theorem v3930078 : checked 21 3930078 = true := by decide +kernel
theorem v7860158 : checked 22 7860158 = true := by decide +kernel
theorem v7860159 : checked 22 7860159 = true := by decide +kernel
theorem v3930079 : checked 21 3930079 = true := join 21 3930079 (by decide +kernel) v7860158 v7860159
theorem v1965039 : checked 20 1965039 = true := join 20 1965039 (by decide +kernel) v3930078 v3930079
theorem v982519 : checked 19 982519 = true := join 19 982519 (by decide +kernel) v1965038 v1965039
theorem v491259 : checked 18 491259 = true := join 18 491259 (by decide +kernel) v982518 v982519
theorem v245629 : checked 17 245629 = true := join 17 245629 (by decide +kernel) v491258 v491259
theorem v122814 : checked 16 122814 = true := join 16 122814 (by decide +kernel) v245628 v245629
theorem v491260 : checked 18 491260 = true := by decide +kernel
theorem v982522 : checked 19 982522 = true := by decide +kernel
theorem v1965046 : checked 20 1965046 = true := by decide +kernel
theorem v3930094 : checked 21 3930094 = true := by decide +kernel
theorem v7860190 : checked 22 7860190 = true := by decide +kernel
theorem v15720382 : checked 23 15720382 = true := by decide +kernel
theorem v31440766 : checked 24 31440766 = true := by decide +kernel
theorem v31440767 : checked 24 31440767 = true := by decide +kernel
theorem v15720383 : checked 23 15720383 = true := join 23 15720383 (by decide +kernel) v31440766 v31440767
theorem v7860191 : checked 22 7860191 = true := join 22 7860191 (by decide +kernel) v15720382 v15720383
theorem v3930095 : checked 21 3930095 = true := join 21 3930095 (by decide +kernel) v7860190 v7860191
theorem v1965047 : checked 20 1965047 = true := join 20 1965047 (by decide +kernel) v3930094 v3930095
theorem v982523 : checked 19 982523 = true := join 19 982523 (by decide +kernel) v1965046 v1965047
theorem v491261 : checked 18 491261 = true := join 18 491261 (by decide +kernel) v982522 v982523
theorem v245630 : checked 17 245630 = true := join 17 245630 (by decide +kernel) v491260 v491261
theorem v982524 : checked 19 982524 = true := by decide +kernel
theorem v1965050 : checked 20 1965050 = true := by decide +kernel
theorem v3930102 : checked 21 3930102 = true := by decide +kernel
theorem v3930103 : checked 21 3930103 = true := by decide +kernel
theorem v1965051 : checked 20 1965051 = true := join 20 1965051 (by decide +kernel) v3930102 v3930103
theorem v982525 : checked 19 982525 = true := join 19 982525 (by decide +kernel) v1965050 v1965051
theorem v491262 : checked 18 491262 = true := join 18 491262 (by decide +kernel) v982524 v982525
theorem v1965052 : checked 20 1965052 = true := by decide +kernel
theorem v1965053 : checked 20 1965053 = true := by decide +kernel
theorem v982526 : checked 19 982526 = true := join 19 982526 (by decide +kernel) v1965052 v1965053
theorem v3930108 : checked 21 3930108 = true := by decide +kernel
theorem v3930109 : checked 21 3930109 = true := by decide +kernel
theorem v1965054 : checked 20 1965054 = true := join 20 1965054 (by decide +kernel) v3930108 v3930109
theorem v7860220 : checked 22 7860220 = true := by decide +kernel
theorem v7860221 : checked 22 7860221 = true := by decide +kernel
theorem v3930110 : checked 21 3930110 = true := join 21 3930110 (by decide +kernel) v7860220 v7860221
theorem v7860222 : checked 22 7860222 = true := by decide +kernel
theorem v15720446 : checked 23 15720446 = true := by decide +kernel
theorem v31440894 : checked 24 31440894 = true := by decide +kernel
theorem v62881790 : checked 25 62881790 = true := by decide +kernel
theorem v125763582 : checked 26 125763582 = true := by decide +kernel
theorem v251527166 : checked 27 251527166 = true := by decide +kernel
theorem v503054334 : checked 28 503054334 = true := by decide +kernel
theorem v1006108670 : checked 29 1006108670 = true := by decide +kernel
theorem v2012217342 : checked 30 2012217342 = true := by decide +kernel
theorem v4024434686 : checked 31 4024434686 = true := by decide +kernel
theorem v8048869374 : checked 32 8048869374 = true := by decide +kernel
theorem v16097738750 : checked 33 16097738750 = true := by decide +kernel
theorem v32195477502 : checked 34 32195477502 = true := by decide +kernel
theorem v64390955006 : checked 35 64390955006 = true := by decide +kernel
theorem v128781910014 : checked 36 128781910014 = true := by decide +kernel
theorem v257563820030 : checked 37 257563820030 = true := by decide +kernel
theorem v515127640062 : checked 38 515127640062 = true := by decide +kernel
theorem v1030255280126 : checked 39 1030255280126 = true := by decide +kernel
theorem v2060510560254 : checked 40 2060510560254 = true := by decide +kernel
theorem v4121021120510 : checked 41 4121021120510 = true := by decide +kernel
theorem v8242042241022 : checked 42 8242042241022 = true := by decide +kernel
theorem v16484084482046 : checked 43 16484084482046 = true := by decide +kernel
theorem v32968168964094 : checked 44 32968168964094 = true := by decide +kernel
theorem v65936337928190 : checked 45 65936337928190 = true := by decide +kernel
theorem v65936337928191 : checked 45 65936337928191 = true := by decide +kernel
theorem v32968168964095 : checked 44 32968168964095 = true := join 44 32968168964095 (by decide +kernel) v65936337928190 v65936337928191
theorem v16484084482047 : checked 43 16484084482047 = true := join 43 16484084482047 (by decide +kernel) v32968168964094 v32968168964095
theorem v8242042241023 : checked 42 8242042241023 = true := join 42 8242042241023 (by decide +kernel) v16484084482046 v16484084482047
theorem v4121021120511 : checked 41 4121021120511 = true := join 41 4121021120511 (by decide +kernel) v8242042241022 v8242042241023
theorem v2060510560255 : checked 40 2060510560255 = true := join 40 2060510560255 (by decide +kernel) v4121021120510 v4121021120511
theorem v1030255280127 : checked 39 1030255280127 = true := join 39 1030255280127 (by decide +kernel) v2060510560254 v2060510560255
theorem v515127640063 : checked 38 515127640063 = true := join 38 515127640063 (by decide +kernel) v1030255280126 v1030255280127
theorem v257563820031 : checked 37 257563820031 = true := join 37 257563820031 (by decide +kernel) v515127640062 v515127640063
theorem v128781910015 : checked 36 128781910015 = true := join 36 128781910015 (by decide +kernel) v257563820030 v257563820031
theorem v64390955007 : checked 35 64390955007 = true := join 35 64390955007 (by decide +kernel) v128781910014 v128781910015
theorem v32195477503 : checked 34 32195477503 = true := join 34 32195477503 (by decide +kernel) v64390955006 v64390955007
theorem v16097738751 : checked 33 16097738751 = true := join 33 16097738751 (by decide +kernel) v32195477502 v32195477503
theorem v8048869375 : checked 32 8048869375 = true := join 32 8048869375 (by decide +kernel) v16097738750 v16097738751
theorem v4024434687 : checked 31 4024434687 = true := join 31 4024434687 (by decide +kernel) v8048869374 v8048869375
theorem v2012217343 : checked 30 2012217343 = true := join 30 2012217343 (by decide +kernel) v4024434686 v4024434687
theorem v1006108671 : checked 29 1006108671 = true := join 29 1006108671 (by decide +kernel) v2012217342 v2012217343
theorem v503054335 : checked 28 503054335 = true := join 28 503054335 (by decide +kernel) v1006108670 v1006108671
theorem v251527167 : checked 27 251527167 = true := join 27 251527167 (by decide +kernel) v503054334 v503054335
theorem v125763583 : checked 26 125763583 = true := join 26 125763583 (by decide +kernel) v251527166 v251527167
theorem v62881791 : checked 25 62881791 = true := join 25 62881791 (by decide +kernel) v125763582 v125763583
theorem v31440895 : checked 24 31440895 = true := join 24 31440895 (by decide +kernel) v62881790 v62881791
theorem v15720447 : checked 23 15720447 = true := join 23 15720447 (by decide +kernel) v31440894 v31440895
theorem v7860223 : checked 22 7860223 = true := join 22 7860223 (by decide +kernel) v15720446 v15720447
theorem v3930111 : checked 21 3930111 = true := join 21 3930111 (by decide +kernel) v7860222 v7860223
theorem v1965055 : checked 20 1965055 = true := join 20 1965055 (by decide +kernel) v3930110 v3930111
theorem v982527 : checked 19 982527 = true := join 19 982527 (by decide +kernel) v1965054 v1965055
theorem v491263 : checked 18 491263 = true := join 18 491263 (by decide +kernel) v982526 v982527
theorem v245631 : checked 17 245631 = true := join 17 245631 (by decide +kernel) v491262 v491263
theorem v122815 : checked 16 122815 = true := join 16 122815 (by decide +kernel) v245630 v245631
theorem v61407 : checked 15 61407 = true := join 15 61407 (by decide +kernel) v122814 v122815
theorem v30703 : checked 14 30703 = true := join 14 30703 (by decide +kernel) v61406 v61407
theorem v15351 : checked 13 15351 = true := join 13 15351 (by decide +kernel) v30702 v30703
theorem v7675 : checked 12 7675 = true := join 12 7675 (by decide +kernel) v15350 v15351
theorem v3837 : checked 11 3837 = true := join 11 3837 (by decide +kernel) v7674 v7675
theorem v1918 : checked 10 1918 = true := join 10 1918 (by decide +kernel) v3836 v3837
theorem v15352 : checked 13 15352 = true := by decide +kernel
theorem v30706 : checked 14 30706 = true := by decide +kernel
theorem v61414 : checked 15 61414 = true := by decide +kernel
theorem v122830 : checked 16 122830 = true := by decide +kernel
theorem v245662 : checked 17 245662 = true := by decide +kernel
theorem v491326 : checked 18 491326 = true := by decide +kernel
theorem v982654 : checked 19 982654 = true := by decide +kernel
theorem v1965310 : checked 20 1965310 = true := by decide +kernel
theorem v3930622 : checked 21 3930622 = true := by decide +kernel
theorem v7861246 : checked 22 7861246 = true := by decide +kernel
theorem v15722494 : checked 23 15722494 = true := by decide +kernel
theorem v15722495 : checked 23 15722495 = true := by decide +kernel
theorem v7861247 : checked 22 7861247 = true := join 22 7861247 (by decide +kernel) v15722494 v15722495
theorem v3930623 : checked 21 3930623 = true := join 21 3930623 (by decide +kernel) v7861246 v7861247
theorem v1965311 : checked 20 1965311 = true := join 20 1965311 (by decide +kernel) v3930622 v3930623
theorem v982655 : checked 19 982655 = true := join 19 982655 (by decide +kernel) v1965310 v1965311
theorem v491327 : checked 18 491327 = true := join 18 491327 (by decide +kernel) v982654 v982655
theorem v245663 : checked 17 245663 = true := join 17 245663 (by decide +kernel) v491326 v491327
theorem v122831 : checked 16 122831 = true := join 16 122831 (by decide +kernel) v245662 v245663
theorem v61415 : checked 15 61415 = true := join 15 61415 (by decide +kernel) v122830 v122831
theorem v30707 : checked 14 30707 = true := join 14 30707 (by decide +kernel) v61414 v61415
theorem v15353 : checked 13 15353 = true := join 13 15353 (by decide +kernel) v30706 v30707
theorem v7676 : checked 12 7676 = true := join 12 7676 (by decide +kernel) v15352 v15353

end Erdos789

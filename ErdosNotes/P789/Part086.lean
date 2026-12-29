import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v4024 : checked 11 4024 = true := by decide +kernel
theorem v8050 : checked 12 8050 = true := by decide +kernel
theorem v16102 : checked 13 16102 = true := by decide +kernel
theorem v32206 : checked 14 32206 = true := by decide +kernel
theorem v64414 : checked 15 64414 = true := by decide +kernel
theorem v64415 : checked 15 64415 = true := by decide +kernel
theorem v32207 : checked 14 32207 = true := join 14 32207 (by decide +kernel) v64414 v64415
theorem v16103 : checked 13 16103 = true := join 13 16103 (by decide +kernel) v32206 v32207
theorem v8051 : checked 12 8051 = true := join 12 8051 (by decide +kernel) v16102 v16103
theorem v4025 : checked 11 4025 = true := join 11 4025 (by decide +kernel) v8050 v8051
theorem v2012 : checked 10 2012 = true := join 10 2012 (by decide +kernel) v4024 v4025
theorem v8052 : checked 12 8052 = true := by decide +kernel
theorem v16106 : checked 13 16106 = true := by decide +kernel
theorem v32214 : checked 14 32214 = true := by decide +kernel
theorem v64430 : checked 15 64430 = true := by decide +kernel
theorem v128862 : checked 16 128862 = true := by decide +kernel
theorem v257726 : checked 17 257726 = true := by decide +kernel
theorem v257727 : checked 17 257727 = true := by decide +kernel
theorem v128863 : checked 16 128863 = true := join 16 128863 (by decide +kernel) v257726 v257727
theorem v64431 : checked 15 64431 = true := join 15 64431 (by decide +kernel) v128862 v128863
theorem v32215 : checked 14 32215 = true := join 14 32215 (by decide +kernel) v64430 v64431
theorem v16107 : checked 13 16107 = true := join 13 16107 (by decide +kernel) v32214 v32215
theorem v8053 : checked 12 8053 = true := join 12 8053 (by decide +kernel) v16106 v16107
theorem v4026 : checked 11 4026 = true := join 11 4026 (by decide +kernel) v8052 v8053
theorem v16108 : checked 13 16108 = true := by decide +kernel
theorem v32218 : checked 14 32218 = true := by decide +kernel
theorem v64438 : checked 15 64438 = true := by decide +kernel
theorem v64439 : checked 15 64439 = true := by decide +kernel
theorem v32219 : checked 14 32219 = true := join 14 32219 (by decide +kernel) v64438 v64439
theorem v16109 : checked 13 16109 = true := join 13 16109 (by decide +kernel) v32218 v32219
theorem v8054 : checked 12 8054 = true := join 12 8054 (by decide +kernel) v16108 v16109
theorem v32220 : checked 14 32220 = true := by decide +kernel
theorem v64442 : checked 15 64442 = true := by decide +kernel
theorem v128886 : checked 16 128886 = true := by decide +kernel
theorem v257774 : checked 17 257774 = true := by decide +kernel
theorem v515550 : checked 18 515550 = true := by decide +kernel
theorem v1031102 : checked 19 1031102 = true := by decide +kernel
theorem v1031103 : checked 19 1031103 = true := by decide +kernel
theorem v515551 : checked 18 515551 = true := join 18 515551 (by decide +kernel) v1031102 v1031103
theorem v257775 : checked 17 257775 = true := join 17 257775 (by decide +kernel) v515550 v515551
theorem v128887 : checked 16 128887 = true := join 16 128887 (by decide +kernel) v257774 v257775
theorem v64443 : checked 15 64443 = true := join 15 64443 (by decide +kernel) v128886 v128887
theorem v32221 : checked 14 32221 = true := join 14 32221 (by decide +kernel) v64442 v64443
theorem v16110 : checked 13 16110 = true := join 13 16110 (by decide +kernel) v32220 v32221
theorem v64444 : checked 15 64444 = true := by decide +kernel
theorem v128890 : checked 16 128890 = true := by decide +kernel
theorem v257782 : checked 17 257782 = true := by decide +kernel
theorem v515566 : checked 18 515566 = true := by decide +kernel
theorem v1031134 : checked 19 1031134 = true := by decide +kernel
theorem v2062270 : checked 20 2062270 = true := by decide +kernel
theorem v4124542 : checked 21 4124542 = true := by decide +kernel
theorem v4124543 : checked 21 4124543 = true := by decide +kernel
theorem v2062271 : checked 20 2062271 = true := join 20 2062271 (by decide +kernel) v4124542 v4124543
theorem v1031135 : checked 19 1031135 = true := join 19 1031135 (by decide +kernel) v2062270 v2062271
theorem v515567 : checked 18 515567 = true := join 18 515567 (by decide +kernel) v1031134 v1031135
theorem v257783 : checked 17 257783 = true := join 17 257783 (by decide +kernel) v515566 v515567
theorem v128891 : checked 16 128891 = true := join 16 128891 (by decide +kernel) v257782 v257783
theorem v64445 : checked 15 64445 = true := join 15 64445 (by decide +kernel) v128890 v128891
theorem v32222 : checked 14 32222 = true := join 14 32222 (by decide +kernel) v64444 v64445
theorem v128892 : checked 16 128892 = true := by decide +kernel
theorem v128893 : checked 16 128893 = true := by decide +kernel
theorem v64446 : checked 15 64446 = true := join 15 64446 (by decide +kernel) v128892 v128893
theorem v257788 : checked 17 257788 = true := by decide +kernel
theorem v515578 : checked 18 515578 = true := by decide +kernel
theorem v1031158 : checked 19 1031158 = true := by decide +kernel
theorem v2062318 : checked 20 2062318 = true := by decide +kernel
theorem v4124638 : checked 21 4124638 = true := by decide +kernel
theorem v4124639 : checked 21 4124639 = true := by decide +kernel
theorem v2062319 : checked 20 2062319 = true := join 20 2062319 (by decide +kernel) v4124638 v4124639
theorem v1031159 : checked 19 1031159 = true := join 19 1031159 (by decide +kernel) v2062318 v2062319
theorem v515579 : checked 18 515579 = true := join 18 515579 (by decide +kernel) v1031158 v1031159
theorem v257789 : checked 17 257789 = true := join 17 257789 (by decide +kernel) v515578 v515579
theorem v128894 : checked 16 128894 = true := join 16 128894 (by decide +kernel) v257788 v257789
theorem v515580 : checked 18 515580 = true := by decide +kernel
theorem v515581 : checked 18 515581 = true := by decide +kernel
theorem v257790 : checked 17 257790 = true := join 17 257790 (by decide +kernel) v515580 v515581
theorem v515582 : checked 18 515582 = true := by decide +kernel
theorem v2062332 : checked 20 2062332 = true := by decide +kernel
theorem v4124666 : checked 21 4124666 = true := by decide +kernel
theorem v4124667 : checked 21 4124667 = true := by decide +kernel
theorem v2062333 : checked 20 2062333 = true := join 20 2062333 (by decide +kernel) v4124666 v4124667
theorem v1031166 : checked 19 1031166 = true := join 19 1031166 (by decide +kernel) v2062332 v2062333
theorem v2062334 : checked 20 2062334 = true := by decide +kernel
theorem v8249340 : checked 22 8249340 = true := by decide +kernel
theorem v16498682 : checked 23 16498682 = true := by decide +kernel
theorem v32997366 : checked 24 32997366 = true := by decide +kernel
theorem v65994734 : checked 25 65994734 = true := by decide +kernel
theorem v131989470 : checked 26 131989470 = true := by decide +kernel
theorem v131989471 : checked 26 131989471 = true := by decide +kernel
theorem v65994735 : checked 25 65994735 = true := join 25 65994735 (by decide +kernel) v131989470 v131989471
theorem v32997367 : checked 24 32997367 = true := join 24 32997367 (by decide +kernel) v65994734 v65994735
theorem v16498683 : checked 23 16498683 = true := join 23 16498683 (by decide +kernel) v32997366 v32997367
theorem v8249341 : checked 22 8249341 = true := join 22 8249341 (by decide +kernel) v16498682 v16498683
theorem v4124670 : checked 21 4124670 = true := join 21 4124670 (by decide +kernel) v8249340 v8249341
theorem v8249342 : checked 22 8249342 = true := by decide +kernel
theorem v16498686 : checked 23 16498686 = true := by decide +kernel
theorem v32997374 : checked 24 32997374 = true := by decide +kernel
theorem v65994750 : checked 25 65994750 = true := by decide +kernel
theorem v131989502 : checked 26 131989502 = true := by decide +kernel
theorem v263979006 : checked 27 263979006 = true := by decide +kernel
theorem v527958014 : checked 28 527958014 = true := by decide +kernel
theorem v1055916030 : checked 29 1055916030 = true := by decide +kernel
theorem v2111832062 : checked 30 2111832062 = true := by decide +kernel
theorem v4223664126 : checked 31 4223664126 = true := by decide +kernel
theorem v8447328254 : checked 32 8447328254 = true := by decide +kernel
theorem v16894656510 : checked 33 16894656510 = true := by decide +kernel
theorem v33789313022 : checked 34 33789313022 = true := by decide +kernel
theorem v67578626046 : checked 35 67578626046 = true := by decide +kernel
theorem v135157252094 : checked 36 135157252094 = true := by decide +kernel
theorem v270314504190 : checked 37 270314504190 = true := by decide +kernel
theorem v540629008382 : checked 38 540629008382 = true := by decide +kernel
theorem v1081258016766 : checked 39 1081258016766 = true := by decide +kernel
theorem v2162516033534 : checked 40 2162516033534 = true := by decide +kernel
theorem v4325032067070 : checked 41 4325032067070 = true := by decide +kernel
theorem v8650064134142 : checked 42 8650064134142 = true := by decide +kernel
theorem v17300128268286 : checked 43 17300128268286 = true := by decide +kernel
theorem v34600256536574 : checked 44 34600256536574 = true := by decide +kernel
theorem v69200513073150 : checked 45 69200513073150 = true := by decide +kernel
theorem v69200513073151 : checked 45 69200513073151 = true := by decide +kernel
theorem v34600256536575 : checked 44 34600256536575 = true := join 44 34600256536575 (by decide +kernel) v69200513073150 v69200513073151
theorem v17300128268287 : checked 43 17300128268287 = true := join 43 17300128268287 (by decide +kernel) v34600256536574 v34600256536575
theorem v8650064134143 : checked 42 8650064134143 = true := join 42 8650064134143 (by decide +kernel) v17300128268286 v17300128268287
theorem v4325032067071 : checked 41 4325032067071 = true := join 41 4325032067071 (by decide +kernel) v8650064134142 v8650064134143
theorem v2162516033535 : checked 40 2162516033535 = true := join 40 2162516033535 (by decide +kernel) v4325032067070 v4325032067071
theorem v1081258016767 : checked 39 1081258016767 = true := join 39 1081258016767 (by decide +kernel) v2162516033534 v2162516033535
theorem v540629008383 : checked 38 540629008383 = true := join 38 540629008383 (by decide +kernel) v1081258016766 v1081258016767
theorem v270314504191 : checked 37 270314504191 = true := join 37 270314504191 (by decide +kernel) v540629008382 v540629008383
theorem v135157252095 : checked 36 135157252095 = true := join 36 135157252095 (by decide +kernel) v270314504190 v270314504191
theorem v67578626047 : checked 35 67578626047 = true := join 35 67578626047 (by decide +kernel) v135157252094 v135157252095
theorem v33789313023 : checked 34 33789313023 = true := join 34 33789313023 (by decide +kernel) v67578626046 v67578626047
theorem v16894656511 : checked 33 16894656511 = true := join 33 16894656511 (by decide +kernel) v33789313022 v33789313023
theorem v8447328255 : checked 32 8447328255 = true := join 32 8447328255 (by decide +kernel) v16894656510 v16894656511
theorem v4223664127 : checked 31 4223664127 = true := join 31 4223664127 (by decide +kernel) v8447328254 v8447328255
theorem v2111832063 : checked 30 2111832063 = true := join 30 2111832063 (by decide +kernel) v4223664126 v4223664127
theorem v1055916031 : checked 29 1055916031 = true := join 29 1055916031 (by decide +kernel) v2111832062 v2111832063
theorem v527958015 : checked 28 527958015 = true := join 28 527958015 (by decide +kernel) v1055916030 v1055916031
theorem v263979007 : checked 27 263979007 = true := join 27 263979007 (by decide +kernel) v527958014 v527958015
theorem v131989503 : checked 26 131989503 = true := join 26 131989503 (by decide +kernel) v263979006 v263979007
theorem v65994751 : checked 25 65994751 = true := join 25 65994751 (by decide +kernel) v131989502 v131989503
theorem v32997375 : checked 24 32997375 = true := join 24 32997375 (by decide +kernel) v65994750 v65994751
theorem v16498687 : checked 23 16498687 = true := join 23 16498687 (by decide +kernel) v32997374 v32997375
theorem v8249343 : checked 22 8249343 = true := join 22 8249343 (by decide +kernel) v16498686 v16498687
theorem v4124671 : checked 21 4124671 = true := join 21 4124671 (by decide +kernel) v8249342 v8249343
theorem v2062335 : checked 20 2062335 = true := join 20 2062335 (by decide +kernel) v4124670 v4124671
theorem v1031167 : checked 19 1031167 = true := join 19 1031167 (by decide +kernel) v2062334 v2062335
theorem v515583 : checked 18 515583 = true := join 18 515583 (by decide +kernel) v1031166 v1031167
theorem v257791 : checked 17 257791 = true := join 17 257791 (by decide +kernel) v515582 v515583
theorem v128895 : checked 16 128895 = true := join 16 128895 (by decide +kernel) v257790 v257791
theorem v64447 : checked 15 64447 = true := join 15 64447 (by decide +kernel) v128894 v128895
theorem v32223 : checked 14 32223 = true := join 14 32223 (by decide +kernel) v64446 v64447
theorem v16111 : checked 13 16111 = true := join 13 16111 (by decide +kernel) v32222 v32223
theorem v8055 : checked 12 8055 = true := join 12 8055 (by decide +kernel) v16110 v16111
theorem v4027 : checked 11 4027 = true := join 11 4027 (by decide +kernel) v8054 v8055
theorem v2013 : checked 10 2013 = true := join 10 2013 (by decide +kernel) v4026 v4027
theorem v1006 : checked 9 1006 = true := join 9 1006 (by decide +kernel) v2012 v2013

end Erdos789

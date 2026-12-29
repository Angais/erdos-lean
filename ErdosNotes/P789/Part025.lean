import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v3145720 : checked 21 3145720 = true := by decide +kernel
theorem v6291442 : checked 22 6291442 = true := by decide +kernel
theorem v12582886 : checked 23 12582886 = true := by decide +kernel
theorem v25165774 : checked 24 25165774 = true := by decide +kernel
theorem v50331550 : checked 25 50331550 = true := by decide +kernel
theorem v50331551 : checked 25 50331551 = true := by decide +kernel
theorem v25165775 : checked 24 25165775 = true := join 24 25165775 (by decide +kernel) v50331550 v50331551
theorem v12582887 : checked 23 12582887 = true := join 23 12582887 (by decide +kernel) v25165774 v25165775
theorem v6291443 : checked 22 6291443 = true := join 22 6291443 (by decide +kernel) v12582886 v12582887
theorem v3145721 : checked 21 3145721 = true := join 21 3145721 (by decide +kernel) v6291442 v6291443
theorem v1572860 : checked 20 1572860 = true := join 20 1572860 (by decide +kernel) v3145720 v3145721
theorem v6291444 : checked 22 6291444 = true := by decide +kernel
theorem v12582890 : checked 23 12582890 = true := by decide +kernel
theorem v25165782 : checked 24 25165782 = true := by decide +kernel
theorem v50331566 : checked 25 50331566 = true := by decide +kernel
theorem v100663134 : checked 26 100663134 = true := by decide +kernel
theorem v201326270 : checked 27 201326270 = true := by decide +kernel
theorem v201326271 : checked 27 201326271 = true := by decide +kernel
theorem v100663135 : checked 26 100663135 = true := join 26 100663135 (by decide +kernel) v201326270 v201326271
theorem v50331567 : checked 25 50331567 = true := join 25 50331567 (by decide +kernel) v100663134 v100663135
theorem v25165783 : checked 24 25165783 = true := join 24 25165783 (by decide +kernel) v50331566 v50331567
theorem v12582891 : checked 23 12582891 = true := join 23 12582891 (by decide +kernel) v25165782 v25165783
theorem v6291445 : checked 22 6291445 = true := join 22 6291445 (by decide +kernel) v12582890 v12582891
theorem v3145722 : checked 21 3145722 = true := join 21 3145722 (by decide +kernel) v6291444 v6291445
theorem v12582892 : checked 23 12582892 = true := by decide +kernel
theorem v25165786 : checked 24 25165786 = true := by decide +kernel
theorem v50331574 : checked 25 50331574 = true := by decide +kernel
theorem v100663150 : checked 26 100663150 = true := by decide +kernel
theorem v100663151 : checked 26 100663151 = true := by decide +kernel
theorem v50331575 : checked 25 50331575 = true := join 25 50331575 (by decide +kernel) v100663150 v100663151
theorem v25165787 : checked 24 25165787 = true := join 24 25165787 (by decide +kernel) v50331574 v50331575
theorem v12582893 : checked 23 12582893 = true := join 23 12582893 (by decide +kernel) v25165786 v25165787
theorem v6291446 : checked 22 6291446 = true := join 22 6291446 (by decide +kernel) v12582892 v12582893
theorem v25165788 : checked 24 25165788 = true := by decide +kernel
theorem v50331578 : checked 25 50331578 = true := by decide +kernel
theorem v100663158 : checked 26 100663158 = true := by decide +kernel
theorem v201326318 : checked 27 201326318 = true := by decide +kernel
theorem v201326319 : checked 27 201326319 = true := by decide +kernel
theorem v100663159 : checked 26 100663159 = true := join 26 100663159 (by decide +kernel) v201326318 v201326319
theorem v50331579 : checked 25 50331579 = true := join 25 50331579 (by decide +kernel) v100663158 v100663159
theorem v25165789 : checked 24 25165789 = true := join 24 25165789 (by decide +kernel) v50331578 v50331579
theorem v12582894 : checked 23 12582894 = true := join 23 12582894 (by decide +kernel) v25165788 v25165789
theorem v50331580 : checked 25 50331580 = true := by decide +kernel
theorem v100663162 : checked 26 100663162 = true := by decide +kernel
theorem v201326326 : checked 27 201326326 = true := by decide +kernel
theorem v201326327 : checked 27 201326327 = true := by decide +kernel
theorem v100663163 : checked 26 100663163 = true := join 26 100663163 (by decide +kernel) v201326326 v201326327
theorem v50331581 : checked 25 50331581 = true := join 25 50331581 (by decide +kernel) v100663162 v100663163
theorem v25165790 : checked 24 25165790 = true := join 24 25165790 (by decide +kernel) v50331580 v50331581
theorem v100663164 : checked 26 100663164 = true := by decide +kernel
theorem v201326330 : checked 27 201326330 = true := by decide +kernel
theorem v402652662 : checked 28 402652662 = true := by decide +kernel
theorem v402652663 : checked 28 402652663 = true := by decide +kernel
theorem v201326331 : checked 27 201326331 = true := join 27 201326331 (by decide +kernel) v402652662 v402652663
theorem v100663165 : checked 26 100663165 = true := join 26 100663165 (by decide +kernel) v201326330 v201326331
theorem v50331582 : checked 25 50331582 = true := join 25 50331582 (by decide +kernel) v100663164 v100663165
theorem v100663166 : checked 26 100663166 = true := by decide +kernel
theorem v201326334 : checked 27 201326334 = true := by decide +kernel
theorem v402652670 : checked 28 402652670 = true := by decide +kernel
theorem v1610610684 : checked 30 1610610684 = true := by decide +kernel
theorem v1610610685 : checked 30 1610610685 = true := by decide +kernel
theorem v805305342 : checked 29 805305342 = true := join 29 805305342 (by decide +kernel) v1610610684 v1610610685
theorem v1610610686 : checked 30 1610610686 = true := by decide +kernel
theorem v3221221374 : checked 31 3221221374 = true := by decide +kernel
theorem v6442442750 : checked 32 6442442750 = true := by decide +kernel
theorem v12884885502 : checked 33 12884885502 = true := by decide +kernel
theorem v25769771006 : checked 34 25769771006 = true := by decide +kernel
theorem v51539542014 : checked 35 51539542014 = true := by decide +kernel
theorem v103079084030 : checked 36 103079084030 = true := by decide +kernel
theorem v206158168062 : checked 37 206158168062 = true := by decide +kernel
theorem v412316336126 : checked 38 412316336126 = true := by decide +kernel
theorem v824632672254 : checked 39 824632672254 = true := by decide +kernel
theorem v1649265344510 : checked 40 1649265344510 = true := by decide +kernel
theorem v3298530689022 : checked 41 3298530689022 = true := by decide +kernel
theorem v6597061378046 : checked 42 6597061378046 = true := by decide +kernel
theorem v13194122756094 : checked 43 13194122756094 = true := by decide +kernel
theorem v26388245512190 : checked 44 26388245512190 = true := by decide +kernel
theorem v52776491024382 : checked 45 52776491024382 = true := by decide +kernel
theorem v105552982048766 : checked 46 105552982048766 = true := by decide +kernel
theorem v105552982048767 : checked 46 105552982048767 = true := by decide +kernel
theorem v52776491024383 : checked 45 52776491024383 = true := join 45 52776491024383 (by decide +kernel) v105552982048766 v105552982048767
theorem v26388245512191 : checked 44 26388245512191 = true := join 44 26388245512191 (by decide +kernel) v52776491024382 v52776491024383
theorem v13194122756095 : checked 43 13194122756095 = true := join 43 13194122756095 (by decide +kernel) v26388245512190 v26388245512191
theorem v6597061378047 : checked 42 6597061378047 = true := join 42 6597061378047 (by decide +kernel) v13194122756094 v13194122756095
theorem v3298530689023 : checked 41 3298530689023 = true := join 41 3298530689023 (by decide +kernel) v6597061378046 v6597061378047
theorem v1649265344511 : checked 40 1649265344511 = true := join 40 1649265344511 (by decide +kernel) v3298530689022 v3298530689023
theorem v824632672255 : checked 39 824632672255 = true := join 39 824632672255 (by decide +kernel) v1649265344510 v1649265344511
theorem v412316336127 : checked 38 412316336127 = true := join 38 412316336127 (by decide +kernel) v824632672254 v824632672255
theorem v206158168063 : checked 37 206158168063 = true := join 37 206158168063 (by decide +kernel) v412316336126 v412316336127
theorem v103079084031 : checked 36 103079084031 = true := join 36 103079084031 (by decide +kernel) v206158168062 v206158168063
theorem v51539542015 : checked 35 51539542015 = true := join 35 51539542015 (by decide +kernel) v103079084030 v103079084031
theorem v25769771007 : checked 34 25769771007 = true := join 34 25769771007 (by decide +kernel) v51539542014 v51539542015
theorem v12884885503 : checked 33 12884885503 = true := join 33 12884885503 (by decide +kernel) v25769771006 v25769771007
theorem v6442442751 : checked 32 6442442751 = true := join 32 6442442751 (by decide +kernel) v12884885502 v12884885503
theorem v3221221375 : checked 31 3221221375 = true := join 31 3221221375 (by decide +kernel) v6442442750 v6442442751
theorem v1610610687 : checked 30 1610610687 = true := join 30 1610610687 (by decide +kernel) v3221221374 v3221221375
theorem v805305343 : checked 29 805305343 = true := join 29 805305343 (by decide +kernel) v1610610686 v1610610687
theorem v402652671 : checked 28 402652671 = true := join 28 402652671 (by decide +kernel) v805305342 v805305343
theorem v201326335 : checked 27 201326335 = true := join 27 201326335 (by decide +kernel) v402652670 v402652671
theorem v100663167 : checked 26 100663167 = true := join 26 100663167 (by decide +kernel) v201326334 v201326335
theorem v50331583 : checked 25 50331583 = true := join 25 50331583 (by decide +kernel) v100663166 v100663167
theorem v25165791 : checked 24 25165791 = true := join 24 25165791 (by decide +kernel) v50331582 v50331583
theorem v12582895 : checked 23 12582895 = true := join 23 12582895 (by decide +kernel) v25165790 v25165791
theorem v6291447 : checked 22 6291447 = true := join 22 6291447 (by decide +kernel) v12582894 v12582895
theorem v3145723 : checked 21 3145723 = true := join 21 3145723 (by decide +kernel) v6291446 v6291447
theorem v1572861 : checked 20 1572861 = true := join 20 1572861 (by decide +kernel) v3145722 v3145723
theorem v786430 : checked 19 786430 = true := join 19 786430 (by decide +kernel) v1572860 v1572861
theorem v6291448 : checked 22 6291448 = true := by decide +kernel
theorem v12582898 : checked 23 12582898 = true := by decide +kernel
theorem v25165798 : checked 24 25165798 = true := by decide +kernel
theorem v25165799 : checked 24 25165799 = true := by decide +kernel
theorem v12582899 : checked 23 12582899 = true := join 23 12582899 (by decide +kernel) v25165798 v25165799
theorem v6291449 : checked 22 6291449 = true := join 22 6291449 (by decide +kernel) v12582898 v12582899
theorem v3145724 : checked 21 3145724 = true := join 21 3145724 (by decide +kernel) v6291448 v6291449
theorem v12582900 : checked 23 12582900 = true := by decide +kernel
theorem v12582901 : checked 23 12582901 = true := by decide +kernel
theorem v6291450 : checked 22 6291450 = true := join 22 6291450 (by decide +kernel) v12582900 v12582901
theorem v25165804 : checked 24 25165804 = true := by decide +kernel
theorem v50331610 : checked 25 50331610 = true := by decide +kernel
theorem v100663222 : checked 26 100663222 = true := by decide +kernel
theorem v100663223 : checked 26 100663223 = true := by decide +kernel
theorem v50331611 : checked 25 50331611 = true := join 25 50331611 (by decide +kernel) v100663222 v100663223
theorem v25165805 : checked 24 25165805 = true := join 24 25165805 (by decide +kernel) v50331610 v50331611
theorem v12582902 : checked 23 12582902 = true := join 23 12582902 (by decide +kernel) v25165804 v25165805
theorem v50331612 : checked 25 50331612 = true := by decide +kernel
theorem v100663226 : checked 26 100663226 = true := by decide +kernel
theorem v100663227 : checked 26 100663227 = true := by decide +kernel
theorem v50331613 : checked 25 50331613 = true := join 25 50331613 (by decide +kernel) v100663226 v100663227
theorem v25165806 : checked 24 25165806 = true := join 24 25165806 (by decide +kernel) v50331612 v50331613
theorem v50331614 : checked 25 50331614 = true := by decide +kernel
theorem v100663230 : checked 26 100663230 = true := by decide +kernel
theorem v201326462 : checked 27 201326462 = true := by decide +kernel
theorem v402652926 : checked 28 402652926 = true := by decide +kernel
theorem v805305854 : checked 29 805305854 = true := by decide +kernel
theorem v1610611710 : checked 30 1610611710 = true := by decide +kernel
theorem v3221223422 : checked 31 3221223422 = true := by decide +kernel
theorem v6442446846 : checked 32 6442446846 = true := by decide +kernel
theorem v12884893694 : checked 33 12884893694 = true := by decide +kernel
theorem v25769787390 : checked 34 25769787390 = true := by decide +kernel
theorem v51539574782 : checked 35 51539574782 = true := by decide +kernel
theorem v103079149566 : checked 36 103079149566 = true := by decide +kernel
theorem v206158299134 : checked 37 206158299134 = true := by decide +kernel
theorem v412316598270 : checked 38 412316598270 = true := by decide +kernel
theorem v824633196542 : checked 39 824633196542 = true := by decide +kernel
theorem v1649266393086 : checked 40 1649266393086 = true := by decide +kernel
theorem v3298532786174 : checked 41 3298532786174 = true := by decide +kernel
theorem v6597065572350 : checked 42 6597065572350 = true := by decide +kernel
theorem v13194131144702 : checked 43 13194131144702 = true := by decide +kernel
theorem v26388262289406 : checked 44 26388262289406 = true := by decide +kernel
theorem v52776524578814 : checked 45 52776524578814 = true := by decide +kernel
theorem v105553049157630 : checked 46 105553049157630 = true := by decide +kernel
theorem v105553049157631 : checked 46 105553049157631 = true := by decide +kernel
theorem v52776524578815 : checked 45 52776524578815 = true := join 45 52776524578815 (by decide +kernel) v105553049157630 v105553049157631
theorem v26388262289407 : checked 44 26388262289407 = true := join 44 26388262289407 (by decide +kernel) v52776524578814 v52776524578815
theorem v13194131144703 : checked 43 13194131144703 = true := join 43 13194131144703 (by decide +kernel) v26388262289406 v26388262289407
theorem v6597065572351 : checked 42 6597065572351 = true := join 42 6597065572351 (by decide +kernel) v13194131144702 v13194131144703
theorem v3298532786175 : checked 41 3298532786175 = true := join 41 3298532786175 (by decide +kernel) v6597065572350 v6597065572351
theorem v1649266393087 : checked 40 1649266393087 = true := join 40 1649266393087 (by decide +kernel) v3298532786174 v3298532786175
theorem v824633196543 : checked 39 824633196543 = true := join 39 824633196543 (by decide +kernel) v1649266393086 v1649266393087
theorem v412316598271 : checked 38 412316598271 = true := join 38 412316598271 (by decide +kernel) v824633196542 v824633196543
theorem v206158299135 : checked 37 206158299135 = true := join 37 206158299135 (by decide +kernel) v412316598270 v412316598271
theorem v103079149567 : checked 36 103079149567 = true := join 36 103079149567 (by decide +kernel) v206158299134 v206158299135
theorem v51539574783 : checked 35 51539574783 = true := join 35 51539574783 (by decide +kernel) v103079149566 v103079149567
theorem v25769787391 : checked 34 25769787391 = true := join 34 25769787391 (by decide +kernel) v51539574782 v51539574783
theorem v12884893695 : checked 33 12884893695 = true := join 33 12884893695 (by decide +kernel) v25769787390 v25769787391
theorem v6442446847 : checked 32 6442446847 = true := join 32 6442446847 (by decide +kernel) v12884893694 v12884893695
theorem v3221223423 : checked 31 3221223423 = true := join 31 3221223423 (by decide +kernel) v6442446846 v6442446847
theorem v1610611711 : checked 30 1610611711 = true := join 30 1610611711 (by decide +kernel) v3221223422 v3221223423
theorem v805305855 : checked 29 805305855 = true := join 29 805305855 (by decide +kernel) v1610611710 v1610611711
theorem v402652927 : checked 28 402652927 = true := join 28 402652927 (by decide +kernel) v805305854 v805305855
theorem v201326463 : checked 27 201326463 = true := join 27 201326463 (by decide +kernel) v402652926 v402652927
theorem v100663231 : checked 26 100663231 = true := join 26 100663231 (by decide +kernel) v201326462 v201326463
theorem v50331615 : checked 25 50331615 = true := join 25 50331615 (by decide +kernel) v100663230 v100663231
theorem v25165807 : checked 24 25165807 = true := join 24 25165807 (by decide +kernel) v50331614 v50331615
theorem v12582903 : checked 23 12582903 = true := join 23 12582903 (by decide +kernel) v25165806 v25165807
theorem v6291451 : checked 22 6291451 = true := join 22 6291451 (by decide +kernel) v12582902 v12582903
theorem v3145725 : checked 21 3145725 = true := join 21 3145725 (by decide +kernel) v6291450 v6291451
theorem v1572862 : checked 20 1572862 = true := join 20 1572862 (by decide +kernel) v3145724 v3145725

end Erdos789

import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v98296 : checked 16 98296 = true := by decide +kernel
theorem v196594 : checked 17 196594 = true := by decide +kernel
theorem v393190 : checked 18 393190 = true := by decide +kernel
theorem v786382 : checked 19 786382 = true := by decide +kernel
theorem v1572766 : checked 20 1572766 = true := by decide +kernel
theorem v3145534 : checked 21 3145534 = true := by decide +kernel
theorem v6291070 : checked 22 6291070 = true := by decide +kernel
theorem v12582142 : checked 23 12582142 = true := by decide +kernel
theorem v25164286 : checked 24 25164286 = true := by decide +kernel
theorem v50328574 : checked 25 50328574 = true := by decide +kernel
theorem v100657150 : checked 26 100657150 = true := by decide +kernel
theorem v100657151 : checked 26 100657151 = true := by decide +kernel
theorem v50328575 : checked 25 50328575 = true := join 25 50328575 (by decide +kernel) v100657150 v100657151
theorem v25164287 : checked 24 25164287 = true := join 24 25164287 (by decide +kernel) v50328574 v50328575
theorem v12582143 : checked 23 12582143 = true := join 23 12582143 (by decide +kernel) v25164286 v25164287
theorem v6291071 : checked 22 6291071 = true := join 22 6291071 (by decide +kernel) v12582142 v12582143
theorem v3145535 : checked 21 3145535 = true := join 21 3145535 (by decide +kernel) v6291070 v6291071
theorem v1572767 : checked 20 1572767 = true := join 20 1572767 (by decide +kernel) v3145534 v3145535
theorem v786383 : checked 19 786383 = true := join 19 786383 (by decide +kernel) v1572766 v1572767
theorem v393191 : checked 18 393191 = true := join 18 393191 (by decide +kernel) v786382 v786383
theorem v196595 : checked 17 196595 = true := join 17 196595 (by decide +kernel) v393190 v393191
theorem v98297 : checked 16 98297 = true := join 16 98297 (by decide +kernel) v196594 v196595
theorem v49148 : checked 15 49148 = true := join 15 49148 (by decide +kernel) v98296 v98297
theorem v196596 : checked 17 196596 = true := by decide +kernel
theorem v393194 : checked 18 393194 = true := by decide +kernel
theorem v786390 : checked 19 786390 = true := by decide +kernel
theorem v1572782 : checked 20 1572782 = true := by decide +kernel
theorem v3145566 : checked 21 3145566 = true := by decide +kernel
theorem v6291134 : checked 22 6291134 = true := by decide +kernel
theorem v12582270 : checked 23 12582270 = true := by decide +kernel
theorem v25164542 : checked 24 25164542 = true := by decide +kernel
theorem v50329086 : checked 25 50329086 = true := by decide +kernel
theorem v100658174 : checked 26 100658174 = true := by decide +kernel
theorem v100658175 : checked 26 100658175 = true := by decide +kernel
theorem v50329087 : checked 25 50329087 = true := join 25 50329087 (by decide +kernel) v100658174 v100658175
theorem v25164543 : checked 24 25164543 = true := join 24 25164543 (by decide +kernel) v50329086 v50329087
theorem v12582271 : checked 23 12582271 = true := join 23 12582271 (by decide +kernel) v25164542 v25164543
theorem v6291135 : checked 22 6291135 = true := join 22 6291135 (by decide +kernel) v12582270 v12582271
theorem v3145567 : checked 21 3145567 = true := join 21 3145567 (by decide +kernel) v6291134 v6291135
theorem v1572783 : checked 20 1572783 = true := join 20 1572783 (by decide +kernel) v3145566 v3145567
theorem v786391 : checked 19 786391 = true := join 19 786391 (by decide +kernel) v1572782 v1572783
theorem v393195 : checked 18 393195 = true := join 18 393195 (by decide +kernel) v786390 v786391
theorem v196597 : checked 17 196597 = true := join 17 196597 (by decide +kernel) v393194 v393195
theorem v98298 : checked 16 98298 = true := join 16 98298 (by decide +kernel) v196596 v196597
theorem v393196 : checked 18 393196 = true := by decide +kernel
theorem v786394 : checked 19 786394 = true := by decide +kernel
theorem v1572790 : checked 20 1572790 = true := by decide +kernel
theorem v3145582 : checked 21 3145582 = true := by decide +kernel
theorem v6291166 : checked 22 6291166 = true := by decide +kernel
theorem v12582334 : checked 23 12582334 = true := by decide +kernel
theorem v25164670 : checked 24 25164670 = true := by decide +kernel
theorem v50329342 : checked 25 50329342 = true := by decide +kernel
theorem v100658686 : checked 26 100658686 = true := by decide +kernel
theorem v201317374 : checked 27 201317374 = true := by decide +kernel
theorem v402634750 : checked 28 402634750 = true := by decide +kernel
theorem v402634751 : checked 28 402634751 = true := by decide +kernel
theorem v201317375 : checked 27 201317375 = true := join 27 201317375 (by decide +kernel) v402634750 v402634751
theorem v100658687 : checked 26 100658687 = true := join 26 100658687 (by decide +kernel) v201317374 v201317375
theorem v50329343 : checked 25 50329343 = true := join 25 50329343 (by decide +kernel) v100658686 v100658687
theorem v25164671 : checked 24 25164671 = true := join 24 25164671 (by decide +kernel) v50329342 v50329343
theorem v12582335 : checked 23 12582335 = true := join 23 12582335 (by decide +kernel) v25164670 v25164671
theorem v6291167 : checked 22 6291167 = true := join 22 6291167 (by decide +kernel) v12582334 v12582335
theorem v3145583 : checked 21 3145583 = true := join 21 3145583 (by decide +kernel) v6291166 v6291167
theorem v1572791 : checked 20 1572791 = true := join 20 1572791 (by decide +kernel) v3145582 v3145583
theorem v786395 : checked 19 786395 = true := join 19 786395 (by decide +kernel) v1572790 v1572791
theorem v393197 : checked 18 393197 = true := join 18 393197 (by decide +kernel) v786394 v786395
theorem v196598 : checked 17 196598 = true := join 17 196598 (by decide +kernel) v393196 v393197
theorem v786396 : checked 19 786396 = true := by decide +kernel
theorem v1572794 : checked 20 1572794 = true := by decide +kernel
theorem v3145590 : checked 21 3145590 = true := by decide +kernel
theorem v6291182 : checked 22 6291182 = true := by decide +kernel
theorem v12582366 : checked 23 12582366 = true := by decide +kernel
theorem v25164734 : checked 24 25164734 = true := by decide +kernel
theorem v50329470 : checked 25 50329470 = true := by decide +kernel
theorem v100658942 : checked 26 100658942 = true := by decide +kernel
theorem v201317886 : checked 27 201317886 = true := by decide +kernel
theorem v402635774 : checked 28 402635774 = true := by decide +kernel
theorem v402635775 : checked 28 402635775 = true := by decide +kernel
theorem v201317887 : checked 27 201317887 = true := join 27 201317887 (by decide +kernel) v402635774 v402635775
theorem v100658943 : checked 26 100658943 = true := join 26 100658943 (by decide +kernel) v201317886 v201317887
theorem v50329471 : checked 25 50329471 = true := join 25 50329471 (by decide +kernel) v100658942 v100658943
theorem v25164735 : checked 24 25164735 = true := join 24 25164735 (by decide +kernel) v50329470 v50329471
theorem v12582367 : checked 23 12582367 = true := join 23 12582367 (by decide +kernel) v25164734 v25164735
theorem v6291183 : checked 22 6291183 = true := join 22 6291183 (by decide +kernel) v12582366 v12582367
theorem v3145591 : checked 21 3145591 = true := join 21 3145591 (by decide +kernel) v6291182 v6291183
theorem v1572795 : checked 20 1572795 = true := join 20 1572795 (by decide +kernel) v3145590 v3145591
theorem v786397 : checked 19 786397 = true := join 19 786397 (by decide +kernel) v1572794 v1572795
theorem v393198 : checked 18 393198 = true := join 18 393198 (by decide +kernel) v786396 v786397
theorem v1572796 : checked 20 1572796 = true := by decide +kernel
theorem v3145594 : checked 21 3145594 = true := by decide +kernel
theorem v6291190 : checked 22 6291190 = true := by decide +kernel
theorem v12582382 : checked 23 12582382 = true := by decide +kernel
theorem v25164766 : checked 24 25164766 = true := by decide +kernel
theorem v50329534 : checked 25 50329534 = true := by decide +kernel
theorem v100659070 : checked 26 100659070 = true := by decide +kernel
theorem v201318142 : checked 27 201318142 = true := by decide +kernel
theorem v402636286 : checked 28 402636286 = true := by decide +kernel
theorem v402636287 : checked 28 402636287 = true := by decide +kernel
theorem v201318143 : checked 27 201318143 = true := join 27 201318143 (by decide +kernel) v402636286 v402636287
theorem v100659071 : checked 26 100659071 = true := join 26 100659071 (by decide +kernel) v201318142 v201318143
theorem v50329535 : checked 25 50329535 = true := join 25 50329535 (by decide +kernel) v100659070 v100659071
theorem v25164767 : checked 24 25164767 = true := join 24 25164767 (by decide +kernel) v50329534 v50329535
theorem v12582383 : checked 23 12582383 = true := join 23 12582383 (by decide +kernel) v25164766 v25164767
theorem v6291191 : checked 22 6291191 = true := join 22 6291191 (by decide +kernel) v12582382 v12582383
theorem v3145595 : checked 21 3145595 = true := join 21 3145595 (by decide +kernel) v6291190 v6291191
theorem v1572797 : checked 20 1572797 = true := join 20 1572797 (by decide +kernel) v3145594 v3145595
theorem v786398 : checked 19 786398 = true := join 19 786398 (by decide +kernel) v1572796 v1572797
theorem v3145596 : checked 21 3145596 = true := by decide +kernel
theorem v6291194 : checked 22 6291194 = true := by decide +kernel
theorem v12582390 : checked 23 12582390 = true := by decide +kernel
theorem v25164782 : checked 24 25164782 = true := by decide +kernel
theorem v50329566 : checked 25 50329566 = true := by decide +kernel
theorem v100659134 : checked 26 100659134 = true := by decide +kernel
theorem v201318270 : checked 27 201318270 = true := by decide +kernel
theorem v402636542 : checked 28 402636542 = true := by decide +kernel
theorem v402636543 : checked 28 402636543 = true := by decide +kernel
theorem v201318271 : checked 27 201318271 = true := join 27 201318271 (by decide +kernel) v402636542 v402636543
theorem v100659135 : checked 26 100659135 = true := join 26 100659135 (by decide +kernel) v201318270 v201318271
theorem v50329567 : checked 25 50329567 = true := join 25 50329567 (by decide +kernel) v100659134 v100659135
theorem v25164783 : checked 24 25164783 = true := join 24 25164783 (by decide +kernel) v50329566 v50329567
theorem v12582391 : checked 23 12582391 = true := join 23 12582391 (by decide +kernel) v25164782 v25164783
theorem v6291195 : checked 22 6291195 = true := join 22 6291195 (by decide +kernel) v12582390 v12582391
theorem v3145597 : checked 21 3145597 = true := join 21 3145597 (by decide +kernel) v6291194 v6291195
theorem v1572798 : checked 20 1572798 = true := join 20 1572798 (by decide +kernel) v3145596 v3145597
theorem v6291196 : checked 22 6291196 = true := by decide +kernel
theorem v12582394 : checked 23 12582394 = true := by decide +kernel
theorem v25164790 : checked 24 25164790 = true := by decide +kernel
theorem v50329582 : checked 25 50329582 = true := by decide +kernel
theorem v100659166 : checked 26 100659166 = true := by decide +kernel
theorem v201318334 : checked 27 201318334 = true := by decide +kernel
theorem v201318335 : checked 27 201318335 = true := by decide +kernel
theorem v100659167 : checked 26 100659167 = true := join 26 100659167 (by decide +kernel) v201318334 v201318335
theorem v50329583 : checked 25 50329583 = true := join 25 50329583 (by decide +kernel) v100659166 v100659167
theorem v25164791 : checked 24 25164791 = true := join 24 25164791 (by decide +kernel) v50329582 v50329583
theorem v12582395 : checked 23 12582395 = true := join 23 12582395 (by decide +kernel) v25164790 v25164791
theorem v6291197 : checked 22 6291197 = true := join 22 6291197 (by decide +kernel) v12582394 v12582395
theorem v3145598 : checked 21 3145598 = true := join 21 3145598 (by decide +kernel) v6291196 v6291197
theorem v12582396 : checked 23 12582396 = true := by decide +kernel
theorem v25164794 : checked 24 25164794 = true := by decide +kernel
theorem v50329590 : checked 25 50329590 = true := by decide +kernel
theorem v100659182 : checked 26 100659182 = true := by decide +kernel
theorem v100659183 : checked 26 100659183 = true := by decide +kernel
theorem v50329591 : checked 25 50329591 = true := join 25 50329591 (by decide +kernel) v100659182 v100659183
theorem v25164795 : checked 24 25164795 = true := join 24 25164795 (by decide +kernel) v50329590 v50329591
theorem v12582397 : checked 23 12582397 = true := join 23 12582397 (by decide +kernel) v25164794 v25164795
theorem v6291198 : checked 22 6291198 = true := join 22 6291198 (by decide +kernel) v12582396 v12582397
theorem v25164796 : checked 24 25164796 = true := by decide +kernel
theorem v50329594 : checked 25 50329594 = true := by decide +kernel
theorem v100659190 : checked 26 100659190 = true := by decide +kernel
theorem v201318382 : checked 27 201318382 = true := by decide +kernel
theorem v402636766 : checked 28 402636766 = true := by decide +kernel
theorem v805273534 : checked 29 805273534 = true := by decide +kernel
theorem v805273535 : checked 29 805273535 = true := by decide +kernel
theorem v402636767 : checked 28 402636767 = true := join 28 402636767 (by decide +kernel) v805273534 v805273535
theorem v201318383 : checked 27 201318383 = true := join 27 201318383 (by decide +kernel) v402636766 v402636767
theorem v100659191 : checked 26 100659191 = true := join 26 100659191 (by decide +kernel) v201318382 v201318383
theorem v50329595 : checked 25 50329595 = true := join 25 50329595 (by decide +kernel) v100659190 v100659191
theorem v25164797 : checked 24 25164797 = true := join 24 25164797 (by decide +kernel) v50329594 v50329595
theorem v12582398 : checked 23 12582398 = true := join 23 12582398 (by decide +kernel) v25164796 v25164797
theorem v50329596 : checked 25 50329596 = true := by decide +kernel
theorem v100659194 : checked 26 100659194 = true := by decide +kernel
theorem v201318390 : checked 27 201318390 = true := by decide +kernel
theorem v201318391 : checked 27 201318391 = true := by decide +kernel
theorem v100659195 : checked 26 100659195 = true := join 26 100659195 (by decide +kernel) v201318390 v201318391
theorem v50329597 : checked 25 50329597 = true := join 25 50329597 (by decide +kernel) v100659194 v100659195
theorem v25164798 : checked 24 25164798 = true := join 24 25164798 (by decide +kernel) v50329596 v50329597
theorem v100659196 : checked 26 100659196 = true := by decide +kernel
theorem v201318394 : checked 27 201318394 = true := by decide +kernel
theorem v402636790 : checked 28 402636790 = true := by decide +kernel
theorem v805273582 : checked 29 805273582 = true := by decide +kernel
theorem v1610547166 : checked 30 1610547166 = true := by decide +kernel
theorem v3221094334 : checked 31 3221094334 = true := by decide +kernel
theorem v6442188670 : checked 32 6442188670 = true := by decide +kernel
theorem v12884377342 : checked 33 12884377342 = true := by decide +kernel
theorem v25768754686 : checked 34 25768754686 = true := by decide +kernel
theorem v25768754687 : checked 34 25768754687 = true := by decide +kernel
theorem v12884377343 : checked 33 12884377343 = true := join 33 12884377343 (by decide +kernel) v25768754686 v25768754687
theorem v6442188671 : checked 32 6442188671 = true := join 32 6442188671 (by decide +kernel) v12884377342 v12884377343
theorem v3221094335 : checked 31 3221094335 = true := join 31 3221094335 (by decide +kernel) v6442188670 v6442188671
theorem v1610547167 : checked 30 1610547167 = true := join 30 1610547167 (by decide +kernel) v3221094334 v3221094335
theorem v805273583 : checked 29 805273583 = true := join 29 805273583 (by decide +kernel) v1610547166 v1610547167
theorem v402636791 : checked 28 402636791 = true := join 28 402636791 (by decide +kernel) v805273582 v805273583
theorem v201318395 : checked 27 201318395 = true := join 27 201318395 (by decide +kernel) v402636790 v402636791
theorem v100659197 : checked 26 100659197 = true := join 26 100659197 (by decide +kernel) v201318394 v201318395
theorem v50329598 : checked 25 50329598 = true := join 25 50329598 (by decide +kernel) v100659196 v100659197
theorem v100659198 : checked 26 100659198 = true := by decide +kernel
theorem v402636796 : checked 28 402636796 = true := by decide +kernel
theorem v402636797 : checked 28 402636797 = true := by decide +kernel
theorem v201318398 : checked 27 201318398 = true := join 27 201318398 (by decide +kernel) v402636796 v402636797
theorem v402636798 : checked 28 402636798 = true := by decide +kernel
theorem v805273598 : checked 29 805273598 = true := by decide +kernel
theorem v1610547198 : checked 30 1610547198 = true := by decide +kernel
theorem v3221094398 : checked 31 3221094398 = true := by decide +kernel
theorem v6442188798 : checked 32 6442188798 = true := by decide +kernel
theorem v12884377598 : checked 33 12884377598 = true := by decide +kernel
theorem v25768755198 : checked 34 25768755198 = true := by decide +kernel
theorem v51537510398 : checked 35 51537510398 = true := by decide +kernel
theorem v103075020798 : checked 36 103075020798 = true := by decide +kernel
theorem v206150041598 : checked 37 206150041598 = true := by decide +kernel
theorem v412300083198 : checked 38 412300083198 = true := by decide +kernel
theorem v824600166398 : checked 39 824600166398 = true := by decide +kernel
theorem v1649200332798 : checked 40 1649200332798 = true := by decide +kernel
theorem v3298400665598 : checked 41 3298400665598 = true := by decide +kernel
theorem v6596801331198 : checked 42 6596801331198 = true := by decide +kernel
theorem v13193602662398 : checked 43 13193602662398 = true := by decide +kernel
theorem v26387205324798 : checked 44 26387205324798 = true := by decide +kernel
theorem v52774410649598 : checked 45 52774410649598 = true := by decide +kernel
theorem v105548821299198 : checked 46 105548821299198 = true := by decide +kernel
theorem v211097642598398 : checked 47 211097642598398 = true := by decide +kernel
theorem v211097642598399 : checked 47 211097642598399 = true := by decide +kernel
theorem v105548821299199 : checked 46 105548821299199 = true := join 46 105548821299199 (by decide +kernel) v211097642598398 v211097642598399
theorem v52774410649599 : checked 45 52774410649599 = true := join 45 52774410649599 (by decide +kernel) v105548821299198 v105548821299199
theorem v26387205324799 : checked 44 26387205324799 = true := join 44 26387205324799 (by decide +kernel) v52774410649598 v52774410649599
theorem v13193602662399 : checked 43 13193602662399 = true := join 43 13193602662399 (by decide +kernel) v26387205324798 v26387205324799
theorem v6596801331199 : checked 42 6596801331199 = true := join 42 6596801331199 (by decide +kernel) v13193602662398 v13193602662399
theorem v3298400665599 : checked 41 3298400665599 = true := join 41 3298400665599 (by decide +kernel) v6596801331198 v6596801331199
theorem v1649200332799 : checked 40 1649200332799 = true := join 40 1649200332799 (by decide +kernel) v3298400665598 v3298400665599
theorem v824600166399 : checked 39 824600166399 = true := join 39 824600166399 (by decide +kernel) v1649200332798 v1649200332799
theorem v412300083199 : checked 38 412300083199 = true := join 38 412300083199 (by decide +kernel) v824600166398 v824600166399
theorem v206150041599 : checked 37 206150041599 = true := join 37 206150041599 (by decide +kernel) v412300083198 v412300083199
theorem v103075020799 : checked 36 103075020799 = true := join 36 103075020799 (by decide +kernel) v206150041598 v206150041599
theorem v51537510399 : checked 35 51537510399 = true := join 35 51537510399 (by decide +kernel) v103075020798 v103075020799
theorem v25768755199 : checked 34 25768755199 = true := join 34 25768755199 (by decide +kernel) v51537510398 v51537510399
theorem v12884377599 : checked 33 12884377599 = true := join 33 12884377599 (by decide +kernel) v25768755198 v25768755199
theorem v6442188799 : checked 32 6442188799 = true := join 32 6442188799 (by decide +kernel) v12884377598 v12884377599
theorem v3221094399 : checked 31 3221094399 = true := join 31 3221094399 (by decide +kernel) v6442188798 v6442188799
theorem v1610547199 : checked 30 1610547199 = true := join 30 1610547199 (by decide +kernel) v3221094398 v3221094399
theorem v805273599 : checked 29 805273599 = true := join 29 805273599 (by decide +kernel) v1610547198 v1610547199
theorem v402636799 : checked 28 402636799 = true := join 28 402636799 (by decide +kernel) v805273598 v805273599
theorem v201318399 : checked 27 201318399 = true := join 27 201318399 (by decide +kernel) v402636798 v402636799
theorem v100659199 : checked 26 100659199 = true := join 26 100659199 (by decide +kernel) v201318398 v201318399
theorem v50329599 : checked 25 50329599 = true := join 25 50329599 (by decide +kernel) v100659198 v100659199
theorem v25164799 : checked 24 25164799 = true := join 24 25164799 (by decide +kernel) v50329598 v50329599
theorem v12582399 : checked 23 12582399 = true := join 23 12582399 (by decide +kernel) v25164798 v25164799
theorem v6291199 : checked 22 6291199 = true := join 22 6291199 (by decide +kernel) v12582398 v12582399
theorem v3145599 : checked 21 3145599 = true := join 21 3145599 (by decide +kernel) v6291198 v6291199
theorem v1572799 : checked 20 1572799 = true := join 20 1572799 (by decide +kernel) v3145598 v3145599
theorem v786399 : checked 19 786399 = true := join 19 786399 (by decide +kernel) v1572798 v1572799
theorem v393199 : checked 18 393199 = true := join 18 393199 (by decide +kernel) v786398 v786399
theorem v196599 : checked 17 196599 = true := join 17 196599 (by decide +kernel) v393198 v393199
theorem v98299 : checked 16 98299 = true := join 16 98299 (by decide +kernel) v196598 v196599
theorem v49149 : checked 15 49149 = true := join 15 49149 (by decide +kernel) v98298 v98299
theorem v24574 : checked 14 24574 = true := join 14 24574 (by decide +kernel) v49148 v49149

end Erdos789

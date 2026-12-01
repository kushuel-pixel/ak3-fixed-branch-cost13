import AK3FactorThirdCover
import AK3FactorDfaCandidateDone
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
def cutBuckets : List CutBucket := [
(cand00,cutMask00),
(cand01,cutMask01),
(cand02,cutMask02),
(cand03,cutMask03),
(cand04,cutMask04),
(cand05,cutMask05),
(cand06,cutMask06),
(cand07,cutMask07),
(cand08,cutMask08),
(cand09,cutMask09),
(cand10,cutMask10),
(cand11,cutMask11),
(cand12,cutMask12),
(cand13,cutMask13),
(cand14,cutMask14),
(cand15,cutMask15),
(cand16,cutMask16),
(cand17,cutMask17),
(cand18,cutMask18),
(cand19,cutMask19),
(cand20,cutMask20),
(cand21,cutMask21),
(cand22,cutMask22),
(cand23,cutMask23),
(cand24,cutMask24),
(cand25,cutMask25),
(cand26,cutMask26),
(cand27,cutMask27),
(cand28,cutMask28),
(cand29,cutMask29),
(cand30,cutMask30),
(cand31,cutMask31),
(cand32,cutMask32),
(cand33,cutMask33),
(cand34,cutMask34),
(cand35,cutMask35)]
private theorem count00 : (cutBucketRemaining (cand00,cutMask00)).length = 77 := by decide +kernel
private theorem count01 : (cutBucketRemaining (cand01,cutMask01)).length = 68 := by decide +kernel
private theorem count02 : (cutBucketRemaining (cand02,cutMask02)).length = 76 := by decide +kernel
private theorem count03 : (cutBucketRemaining (cand03,cutMask03)).length = 73 := by decide +kernel
private theorem count04 : (cutBucketRemaining (cand04,cutMask04)).length = 70 := by decide +kernel
private theorem count05 : (cutBucketRemaining (cand05,cutMask05)).length = 81 := by decide +kernel
private theorem count06 : (cutBucketRemaining (cand06,cutMask06)).length = 69 := by decide +kernel
private theorem count07 : (cutBucketRemaining (cand07,cutMask07)).length = 60 := by decide +kernel
private theorem count08 : (cutBucketRemaining (cand08,cutMask08)).length = 67 := by decide +kernel
private theorem count09 : (cutBucketRemaining (cand09,cutMask09)).length = 72 := by decide +kernel
private theorem count10 : (cutBucketRemaining (cand10,cutMask10)).length = 84 := by decide +kernel
private theorem count11 : (cutBucketRemaining (cand11,cutMask11)).length = 76 := by decide +kernel
private theorem count12 : (cutBucketRemaining (cand12,cutMask12)).length = 83 := by decide +kernel
private theorem count13 : (cutBucketRemaining (cand13,cutMask13)).length = 67 := by decide +kernel
private theorem count14 : (cutBucketRemaining (cand14,cutMask14)).length = 62 := by decide +kernel
private theorem count15 : (cutBucketRemaining (cand15,cutMask15)).length = 85 := by decide +kernel
private theorem count16 : (cutBucketRemaining (cand16,cutMask16)).length = 87 := by decide +kernel
private theorem count17 : (cutBucketRemaining (cand17,cutMask17)).length = 72 := by decide +kernel
private theorem count18 : (cutBucketRemaining (cand18,cutMask18)).length = 70 := by decide +kernel
private theorem count19 : (cutBucketRemaining (cand19,cutMask19)).length = 71 := by decide +kernel
private theorem count20 : (cutBucketRemaining (cand20,cutMask20)).length = 70 := by decide +kernel
private theorem count21 : (cutBucketRemaining (cand21,cutMask21)).length = 79 := by decide +kernel
private theorem count22 : (cutBucketRemaining (cand22,cutMask22)).length = 79 := by decide +kernel
private theorem count23 : (cutBucketRemaining (cand23,cutMask23)).length = 70 := by decide +kernel
private theorem count24 : (cutBucketRemaining (cand24,cutMask24)).length = 85 := by decide +kernel
private theorem count25 : (cutBucketRemaining (cand25,cutMask25)).length = 81 := by decide +kernel
private theorem count26 : (cutBucketRemaining (cand26,cutMask26)).length = 58 := by decide +kernel
private theorem count27 : (cutBucketRemaining (cand27,cutMask27)).length = 91 := by decide +kernel
private theorem count28 : (cutBucketRemaining (cand28,cutMask28)).length = 58 := by decide +kernel
private theorem count29 : (cutBucketRemaining (cand29,cutMask29)).length = 60 := by decide +kernel
private theorem count30 : (cutBucketRemaining (cand30,cutMask30)).length = 91 := by decide +kernel
private theorem count31 : (cutBucketRemaining (cand31,cutMask31)).length = 78 := by decide +kernel
private theorem count32 : (cutBucketRemaining (cand32,cutMask32)).length = 74 := by decide +kernel
private theorem count33 : (cutBucketRemaining (cand33,cutMask33)).length = 60 := by decide +kernel
private theorem count34 : (cutBucketRemaining (cand34,cutMask34)).length = 70 := by decide +kernel
private theorem count35 : (cutBucketRemaining (cand35,cutMask35)).length = 61 := by decide +kernel

theorem exact_list_count : (cutRemaining cutBuckets).length = 2635 := by
  simp only [cutRemaining,cutBuckets,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,count00,count01,count02,count03,count04,count05,count06,count07,count08,count09,count10,count11,count12,count13,count14,count15,count16,count17,count18,count19,count20,count21,count22,count23,count24,count25,count26,count27,count28,count29,count30,count31,count32,count33,count34,count35]
#print axioms exact_list_count
end AK3.FactorLower.Shortlist


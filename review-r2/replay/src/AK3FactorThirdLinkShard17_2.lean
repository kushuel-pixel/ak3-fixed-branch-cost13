import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard17
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert17_2 : checkLinkSlice cand17 linkMask17 40 20 = true := by decide +kernel
#print axioms linkCert17_2
end AK3.FactorLower.Shortlist

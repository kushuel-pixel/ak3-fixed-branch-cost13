import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard05
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert05_1 : checkLinkSlice cand05 linkMask05 20 20 = true := by decide +kernel
#print axioms linkCert05_1
end AK3.FactorLower.Shortlist

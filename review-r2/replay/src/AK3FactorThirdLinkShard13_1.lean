import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard13
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert13_1 : checkLinkSlice cand13 linkMask13 20 20 = true := by decide +kernel
#print axioms linkCert13_1
end AK3.FactorLower.Shortlist

import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard22
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert22_1 : checkLinkSlice cand22 linkMask22 20 20 = true := by decide +kernel
#print axioms linkCert22_1
end AK3.FactorLower.Shortlist

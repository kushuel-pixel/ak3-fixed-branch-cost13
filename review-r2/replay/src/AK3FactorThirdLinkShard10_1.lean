import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard10
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert10_1 : checkLinkSlice cand10 linkMask10 20 20 = true := by decide +kernel
#print axioms linkCert10_1
end AK3.FactorLower.Shortlist

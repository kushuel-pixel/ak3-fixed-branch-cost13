import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard10
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert10_2 : checkLinkSlice cand10 linkMask10 40 20 = true := by decide +kernel
#print axioms linkCert10_2
end AK3.FactorLower.Shortlist

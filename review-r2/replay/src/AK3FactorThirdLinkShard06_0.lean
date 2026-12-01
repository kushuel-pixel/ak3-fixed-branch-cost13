import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard06
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert06_0 : checkLinkSlice cand06 linkMask06 0 20 = true := by decide +kernel
#print axioms linkCert06_0
end AK3.FactorLower.Shortlist

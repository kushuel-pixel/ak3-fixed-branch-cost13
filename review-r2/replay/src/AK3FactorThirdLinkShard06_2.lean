import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard06
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert06_2 : checkLinkSlice cand06 linkMask06 40 20 = true := by decide +kernel
#print axioms linkCert06_2
end AK3.FactorLower.Shortlist

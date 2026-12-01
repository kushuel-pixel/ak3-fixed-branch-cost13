import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard15
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert15_2 : checkLinkSlice cand15 linkMask15 40 20 = true := by decide +kernel
#print axioms linkCert15_2
end AK3.FactorLower.Shortlist

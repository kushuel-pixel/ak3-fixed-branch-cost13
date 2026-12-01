import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard20
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert20_2 : checkLinkSlice cand20 linkMask20 40 20 = true := by decide +kernel
#print axioms linkCert20_2
end AK3.FactorLower.Shortlist

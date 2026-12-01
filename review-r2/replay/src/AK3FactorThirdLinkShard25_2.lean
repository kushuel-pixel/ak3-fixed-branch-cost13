import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard25
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert25_2 : checkLinkSlice cand25 linkMask25 40 20 = true := by decide +kernel
#print axioms linkCert25_2
end AK3.FactorLower.Shortlist

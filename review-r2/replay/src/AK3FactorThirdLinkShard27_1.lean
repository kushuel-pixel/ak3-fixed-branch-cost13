import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard27
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert27_1 : checkLinkSlice cand27 linkMask27 20 20 = true := by decide +kernel
#print axioms linkCert27_1
end AK3.FactorLower.Shortlist

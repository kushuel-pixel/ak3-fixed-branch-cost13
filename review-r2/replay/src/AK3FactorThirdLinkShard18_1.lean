import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard18
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert18_1 : checkLinkSlice cand18 linkMask18 20 20 = true := by decide +kernel
#print axioms linkCert18_1
end AK3.FactorLower.Shortlist

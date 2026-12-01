import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard32
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert32_0 : checkLinkSlice cand32 linkMask32 0 20 = true := by decide +kernel
#print axioms linkCert32_0
end AK3.FactorLower.Shortlist

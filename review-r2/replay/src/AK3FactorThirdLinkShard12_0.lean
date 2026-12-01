import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard12
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert12_0 : checkLinkSlice cand12 linkMask12 0 20 = true := by decide +kernel
#print axioms linkCert12_0
end AK3.FactorLower.Shortlist

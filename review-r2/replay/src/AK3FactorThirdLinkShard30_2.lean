import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard30
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert30_2 : checkLinkSlice cand30 linkMask30 40 20 = true := by decide +kernel
#print axioms linkCert30_2
end AK3.FactorLower.Shortlist

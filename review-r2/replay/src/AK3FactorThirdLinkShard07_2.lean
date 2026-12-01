import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard07
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert07_2 : checkLinkSlice cand07 linkMask07 40 20 = true := by decide +kernel
#print axioms linkCert07_2
end AK3.FactorLower.Shortlist

import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard07
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert07_0 : checkSlice cand07 cutMask07 0 20 = true := by decide +kernel
#print axioms cutCert07_0
end AK3.FactorLower.Shortlist

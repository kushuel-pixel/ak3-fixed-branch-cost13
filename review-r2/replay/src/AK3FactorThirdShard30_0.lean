import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard30
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert30_0 : checkSlice cand30 cutMask30 0 20 = true := by decide +kernel
#print axioms cutCert30_0
end AK3.FactorLower.Shortlist

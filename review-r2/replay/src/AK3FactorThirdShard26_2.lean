import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard26
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert26_2 : checkSlice cand26 cutMask26 40 20 = true := by decide +kernel
#print axioms cutCert26_2
end AK3.FactorLower.Shortlist

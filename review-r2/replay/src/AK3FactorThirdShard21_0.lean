import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard21
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert21_0 : checkSlice cand21 cutMask21 0 20 = true := by decide +kernel
#print axioms cutCert21_0
end AK3.FactorLower.Shortlist

import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard21
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert21_2 : checkSlice cand21 cutMask21 40 20 = true := by decide +kernel
#print axioms cutCert21_2
end AK3.FactorLower.Shortlist

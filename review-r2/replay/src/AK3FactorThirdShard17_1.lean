import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard17
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert17_1 : checkSlice cand17 cutMask17 20 20 = true := by decide +kernel
#print axioms cutCert17_1
end AK3.FactorLower.Shortlist

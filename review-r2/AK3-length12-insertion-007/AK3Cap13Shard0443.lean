import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix443 : List Int := [6,-1,-6,1,6,1]
private def w443_0 : List Int := [6,-1,-1,-1,6,-1,6,-1,-6,1,6,1]
private theorem k443_0 : ClosedSkeleton12 w443_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w443_1 : List Int := [6,1,1,1,6,-1,6,-1,-6,1,6,1]
private theorem k443_1 : ClosedSkeleton12 w443_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w443_2 : List Int := [-1,-1,-1,-6,1,1,6,-1,-6,1,6,1]
private theorem k443_2 : ClosedSkeleton12 w443_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w443_3 : List Int := [1,1,1,-6,1,1,6,-1,-6,1,6,1]
private theorem k443_3 : ClosedSkeleton12 w443_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w443_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w443_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w443_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w443_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w443_3 28 (by decide +kernel))
private def w443_4 : List Int := [-6,1,-6,-6,-6,1,6,-1,-6,1,6,1]
private theorem k443_4 : ClosedSkeleton12 w443_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w443_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w443_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w443_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w443_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w443_4 28 (by decide +kernel))
private def w443_5 : List Int := [-6,1,6,6,6,1,6,-1,-6,1,6,1]
private theorem k443_5 : ClosedSkeleton12 w443_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w443_6 : List Int := [6,6,-1,6,6,6,6,-1,-6,1,6,1]
private theorem k443_6 : ClosedSkeleton12 w443_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w443_7 : List Int := [-1,6,6,6,6,6,6,-1,-6,1,6,1]
private theorem k443_7 : ClosedSkeleton12 w443_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket443 : List (List Int) := [w443_0,w443_1,w443_2,w443_3,w443_4,w443_5,w443_6,w443_7]
private theorem cov443 : dfaShardWords suffix443 6 = bucket443 := by decide +kernel
theorem close443 (v : List Int) (hv : v ∈ dfaShardWords suffix443 6) : ClosedSkeleton12 v := by
  rw [cov443] at hv
  simp only [bucket443,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k443_0
  · exact hv.symm ▸ k443_1
  · exact hv.symm ▸ k443_2
  · exact hv.symm ▸ k443_3
  · exact hv.symm ▸ k443_4
  · exact hv.symm ▸ k443_5
  · exact hv.symm ▸ k443_6
  · exact hv.symm ▸ k443_7
#print axioms close443
end AK3.Cost13.Batch

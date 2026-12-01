import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix186 : List Int := [-1,6,6,-1,6,-1]
private def w186_0 : List Int := [-6,1,-6,-6,-1,-1,-1,6,6,-1,6,-1]
private theorem k186_0 : ClosedSkeleton12 w186_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w186_1 : List Int := [-1,-6,-1,6,-1,-1,-1,6,6,-1,6,-1]
private theorem k186_1 : ClosedSkeleton12 w186_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w186_2 : List Int := [-6,-1,-1,-6,-6,-1,-1,6,6,-1,6,-1]
private theorem k186_2 : ClosedSkeleton12 w186_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w186_3 : List Int := [6,6,-1,-1,6,-1,-1,6,6,-1,6,-1]
private theorem k186_3 : ClosedSkeleton12 w186_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w186_4 : List Int := [-1,6,6,-1,6,-1,-1,6,6,-1,6,-1]
private theorem k186_4 : ClosedSkeleton12 w186_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w186_5 : List Int := [-6,-6,1,-6,-1,-6,-1,6,6,-1,6,-1]
private theorem k186_5 : ClosedSkeleton12 w186_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w186_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w186_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w186_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w186_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w186_5 28 (by decide +kernel))
private def w186_6 : List Int := [6,1,-6,1,1,-6,-1,6,6,-1,6,-1]
private theorem k186_6 : ClosedSkeleton12 w186_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w186_7 : List Int := [1,1,-6,-1,-6,-6,-1,6,6,-1,6,-1]
private theorem k186_7 : ClosedSkeleton12 w186_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w186_8 : List Int := [-1,-1,-1,-6,1,6,-1,6,6,-1,6,-1]
private theorem k186_8 : ClosedSkeleton12 w186_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w186_9 : List Int := [1,1,1,-6,1,6,-1,6,6,-1,6,-1]
private theorem k186_9 : ClosedSkeleton12 w186_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w186_10 : List Int := [-6,1,6,6,6,6,-1,6,6,-1,6,-1]
private theorem k186_10 : ClosedSkeleton12 w186_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket186 : List (List Int) := [w186_0,w186_1,w186_2,w186_3,w186_4,w186_5,w186_6,w186_7,w186_8,w186_9,w186_10]
private theorem cov186 : dfaShardWords suffix186 6 = bucket186 := by decide +kernel
theorem close186 (v : List Int) (hv : v ∈ dfaShardWords suffix186 6) : ClosedSkeleton12 v := by
  rw [cov186] at hv
  simp only [bucket186,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k186_0
  · exact hv.symm ▸ k186_1
  · exact hv.symm ▸ k186_2
  · exact hv.symm ▸ k186_3
  · exact hv.symm ▸ k186_4
  · exact hv.symm ▸ k186_5
  · exact hv.symm ▸ k186_6
  · exact hv.symm ▸ k186_7
  · exact hv.symm ▸ k186_8
  · exact hv.symm ▸ k186_9
  · exact hv.symm ▸ k186_10
#print axioms close186
end AK3.Cost13.Batch

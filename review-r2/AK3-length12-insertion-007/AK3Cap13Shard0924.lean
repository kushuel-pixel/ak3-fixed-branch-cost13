import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix924 : List Int := [-1,6,1,1,6,6]
private def w924_0 : List Int := [6,6,-1,6,6,-1,-1,6,1,1,6,6]
private theorem k924_0 : ClosedSkeleton12 w924_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w924_1 : List Int := [-1,6,6,6,6,-1,-1,6,1,1,6,6]
private theorem k924_1 : ClosedSkeleton12 w924_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w924_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w924_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w924_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w924_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w924_1 28 (by decide +kernel))
private def w924_2 : List Int := [1,-6,-1,-6,-1,-6,-1,6,1,1,6,6]
private theorem k924_2 : ClosedSkeleton12 w924_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w924_3 : List Int := [1,-6,1,-6,-1,-6,-1,6,1,1,6,6]
private theorem k924_3 : ClosedSkeleton12 w924_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w924_4 : List Int := [-1,-1,6,1,1,-6,-1,6,1,1,6,6]
private theorem k924_4 : ClosedSkeleton12 w924_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w924_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w924_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w924_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w924_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w924_4 28 (by decide +kernel))
private def w924_5 : List Int := [6,1,-6,-6,1,-6,-1,6,1,1,6,6]
private theorem k924_5 : ClosedSkeleton12 w924_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w924_6 : List Int := [-1,-6,-1,-6,-1,6,-1,6,1,1,6,6]
private theorem k924_6 : ClosedSkeleton12 w924_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w924_7 : List Int := [-6,1,6,6,-1,6,-1,6,1,1,6,6]
private theorem k924_7 : ClosedSkeleton12 w924_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w924_8 : List Int := [1,6,1,6,1,6,-1,6,1,1,6,6]
private theorem k924_8 : ClosedSkeleton12 w924_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w924_9 : List Int := [6,1,6,6,1,6,-1,6,1,1,6,6]
private theorem k924_9 : ClosedSkeleton12 w924_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w924_10 : List Int := [1,-6,-6,-1,6,6,-1,6,1,1,6,6]
private theorem k924_10 : ClosedSkeleton12 w924_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket924 : List (List Int) := [w924_0,w924_1,w924_2,w924_3,w924_4,w924_5,w924_6,w924_7,w924_8,w924_9,w924_10]
private theorem cov924 : dfaShardWords suffix924 6 = bucket924 := by decide +kernel
theorem close924 (v : List Int) (hv : v ∈ dfaShardWords suffix924 6) : ClosedSkeleton12 v := by
  rw [cov924] at hv
  simp only [bucket924,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k924_0
  · exact hv.symm ▸ k924_1
  · exact hv.symm ▸ k924_2
  · exact hv.symm ▸ k924_3
  · exact hv.symm ▸ k924_4
  · exact hv.symm ▸ k924_5
  · exact hv.symm ▸ k924_6
  · exact hv.symm ▸ k924_7
  · exact hv.symm ▸ k924_8
  · exact hv.symm ▸ k924_9
  · exact hv.symm ▸ k924_10
#print axioms close924
end AK3.Cost13.Batch

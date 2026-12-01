import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix446 : List Int := [6,1,-6,1,6,1]
private def w446_0 : List Int := [-6,1,-6,-6,-6,-1,6,1,-6,1,6,1]
private theorem k446_0 : ClosedSkeleton12 w446_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w446_1 : List Int := [-6,1,6,6,6,-1,6,1,-6,1,6,1]
private theorem k446_1 : ClosedSkeleton12 w446_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w446_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w446_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w446_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w446_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w446_1 28 (by decide +kernel))
private def w446_2 : List Int := [-1,-6,1,1,1,1,6,1,-6,1,6,1]
private theorem k446_2 : ClosedSkeleton12 w446_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w446_3 : List Int := [-6,-6,-6,-1,-6,1,6,1,-6,1,6,1]
private theorem k446_3 : ClosedSkeleton12 w446_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w446_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w446_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w446_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w446_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w446_3 28 (by decide +kernel))
private def w446_4 : List Int := [6,6,6,-1,-6,1,6,1,-6,1,6,1]
private theorem k446_4 : ClosedSkeleton12 w446_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w446_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w446_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w446_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w446_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w446_4 28 (by decide +kernel))
private def w446_5 : List Int := [-6,-1,-6,-6,-6,1,6,1,-6,1,6,1]
private theorem k446_5 : ClosedSkeleton12 w446_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w446_6 : List Int := [-6,-1,6,6,6,1,6,1,-6,1,6,1]
private theorem k446_6 : ClosedSkeleton12 w446_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w446_7 : List Int := [-6,-6,-1,-1,-1,6,6,1,-6,1,6,1]
private theorem k446_7 : ClosedSkeleton12 w446_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w446_8 : List Int := [-6,-6,1,1,1,6,6,1,-6,1,6,1]
private theorem k446_8 : ClosedSkeleton12 w446_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w446_9 : List Int := [6,1,1,-6,1,6,6,1,-6,1,6,1]
private theorem k446_9 : ClosedSkeleton12 w446_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w446_10 : List Int := [6,1,1,6,1,6,6,1,-6,1,6,1]
private theorem k446_10 : ClosedSkeleton12 w446_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w446_11 : List Int := [-6,-1,6,1,6,6,6,1,-6,1,6,1]
private theorem k446_11 : ClosedSkeleton12 w446_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket446 : List (List Int) := [w446_0,w446_1,w446_2,w446_3,w446_4,w446_5,w446_6,w446_7,w446_8,w446_9,w446_10,w446_11]
private theorem cov446 : dfaShardWords suffix446 6 = bucket446 := by decide +kernel
theorem close446 (v : List Int) (hv : v ∈ dfaShardWords suffix446 6) : ClosedSkeleton12 v := by
  rw [cov446] at hv
  simp only [bucket446,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k446_0
  · exact hv.symm ▸ k446_1
  · exact hv.symm ▸ k446_2
  · exact hv.symm ▸ k446_3
  · exact hv.symm ▸ k446_4
  · exact hv.symm ▸ k446_5
  · exact hv.symm ▸ k446_6
  · exact hv.symm ▸ k446_7
  · exact hv.symm ▸ k446_8
  · exact hv.symm ▸ k446_9
  · exact hv.symm ▸ k446_10
  · exact hv.symm ▸ k446_11
#print axioms close446
end AK3.Cost13.Batch

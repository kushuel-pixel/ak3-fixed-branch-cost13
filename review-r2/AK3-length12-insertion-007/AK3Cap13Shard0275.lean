import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix275 : List Int := [-6,-6,-1,-6,1,1]
private def w275_0 : List Int := [-6,-1,-1,-6,-1,-1,-6,-6,-1,-6,1,1]
private theorem k275_0 : ClosedSkeleton12 w275_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w275_1 : List Int := [-6,-1,-6,-1,-6,-1,-6,-6,-1,-6,1,1]
private theorem k275_1 : ClosedSkeleton12 w275_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w275_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w275_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w275_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w275_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w275_1 28 (by decide +kernel))
private def w275_2 : List Int := [-1,6,1,1,-6,-1,-6,-6,-1,-6,1,1]
private theorem k275_2 : ClosedSkeleton12 w275_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w275_3 : List Int := [1,6,1,1,6,-1,-6,-6,-1,-6,1,1]
private theorem k275_3 : ClosedSkeleton12 w275_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w275_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w275_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w275_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w275_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w275_3 28 (by decide +kernel))
private def w275_4 : List Int := [6,1,6,1,6,-1,-6,-6,-1,-6,1,1]
private theorem k275_4 : ClosedSkeleton12 w275_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w275_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w275_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w275_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w275_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w275_4 28 (by decide +kernel))
private def w275_5 : List Int := [-1,-6,1,1,-6,1,-6,-6,-1,-6,1,1]
private theorem k275_5 : ClosedSkeleton12 w275_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w275_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w275_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w275_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w275_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w275_5 28 (by decide +kernel))
private def w275_6 : List Int := [-6,1,6,-1,6,1,-6,-6,-1,-6,1,1]
private theorem k275_6 : ClosedSkeleton12 w275_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w275_7 : List Int := [-6,1,6,1,6,1,-6,-6,-1,-6,1,1]
private theorem k275_7 : ClosedSkeleton12 w275_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w275_8 : List Int := [6,6,1,6,6,1,-6,-6,-1,-6,1,1]
private theorem k275_8 : ClosedSkeleton12 w275_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w275_9 : List Int := [6,-1,-6,-6,-1,-6,-6,-6,-1,-6,1,1]
private theorem k275_9 : ClosedSkeleton12 w275_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w275_10 : List Int := [6,-1,6,6,-1,-6,-6,-6,-1,-6,1,1]
private theorem k275_10 : ClosedSkeleton12 w275_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w275_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w275_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w275_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w275_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w275_10 28 (by decide +kernel))
private def w275_11 : List Int := [6,1,1,1,1,-6,-6,-6,-1,-6,1,1]
private theorem k275_11 : ClosedSkeleton12 w275_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w275_12 : List Int := [-1,-6,1,-6,1,-6,-6,-6,-1,-6,1,1]
private theorem k275_12 : ClosedSkeleton12 w275_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w275_13 : List Int := [1,-6,-6,1,-6,-6,-6,-6,-1,-6,1,1]
private theorem k275_13 : ClosedSkeleton12 w275_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket275 : List (List Int) := [w275_0,w275_1,w275_2,w275_3,w275_4,w275_5,w275_6,w275_7,w275_8,w275_9,w275_10,w275_11,w275_12,w275_13]
private theorem cov275 : dfaShardWords suffix275 6 = bucket275 := by decide +kernel
theorem close275 (v : List Int) (hv : v ∈ dfaShardWords suffix275 6) : ClosedSkeleton12 v := by
  rw [cov275] at hv
  simp only [bucket275,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k275_0
  · exact hv.symm ▸ k275_1
  · exact hv.symm ▸ k275_2
  · exact hv.symm ▸ k275_3
  · exact hv.symm ▸ k275_4
  · exact hv.symm ▸ k275_5
  · exact hv.symm ▸ k275_6
  · exact hv.symm ▸ k275_7
  · exact hv.symm ▸ k275_8
  · exact hv.symm ▸ k275_9
  · exact hv.symm ▸ k275_10
  · exact hv.symm ▸ k275_11
  · exact hv.symm ▸ k275_12
  · exact hv.symm ▸ k275_13
#print axioms close275
end AK3.Cost13.Batch

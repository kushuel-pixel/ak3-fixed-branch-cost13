import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix925 : List Int := [1,6,1,1,6,6]
private def w925_0 : List Int := [-1,-6,-6,1,1,1,1,6,1,1,6,6]
private theorem k925_0 : ClosedSkeleton12 w925_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w925_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w925_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w925_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w925_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w925_0 28 (by decide +kernel))
private def w925_1 : List Int := [1,6,1,1,-6,1,1,6,1,1,6,6]
private theorem k925_1 : ClosedSkeleton12 w925_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w925_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w925_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w925_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w925_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w925_1 28 (by decide +kernel))
private def w925_2 : List Int := [6,1,6,1,-6,1,1,6,1,1,6,6]
private theorem k925_2 : ClosedSkeleton12 w925_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w925_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w925_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w925_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w925_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w925_2 28 (by decide +kernel))
private def w925_3 : List Int := [-6,1,-6,-1,6,1,1,6,1,1,6,6]
private theorem k925_3 : ClosedSkeleton12 w925_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w925_4 : List Int := [6,1,-6,1,6,1,1,6,1,1,6,6]
private theorem k925_4 : ClosedSkeleton12 w925_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w925_5 : List Int := [-6,-1,-1,-1,-1,-6,1,6,1,1,6,6]
private theorem k925_5 : ClosedSkeleton12 w925_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w925_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w925_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w925_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w925_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w925_5 28 (by decide +kernel))
private def w925_6 : List Int := [-1,-1,-1,-1,-6,-6,1,6,1,1,6,6]
private theorem k925_6 : ClosedSkeleton12 w925_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w925_7 : List Int := [-1,-6,1,6,-1,6,1,6,1,1,6,6]
private theorem k925_7 : ClosedSkeleton12 w925_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w925_8 : List Int := [-6,-6,-6,1,1,6,1,6,1,1,6,6]
private theorem k925_8 : ClosedSkeleton12 w925_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w925_9 : List Int := [6,6,6,1,1,6,1,6,1,1,6,6]
private theorem k925_9 : ClosedSkeleton12 w925_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w925_10 : List Int := [1,-6,-1,6,1,6,1,6,1,1,6,6]
private theorem k925_10 : ClosedSkeleton12 w925_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w925_11 : List Int := [1,-6,1,6,1,6,1,6,1,1,6,6]
private theorem k925_11 : ClosedSkeleton12 w925_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w925_12 : List Int := [6,6,1,1,6,6,1,6,1,1,6,6]
private theorem k925_12 : ClosedSkeleton12 w925_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w925_13 : List Int := [1,1,6,6,6,6,1,6,1,1,6,6]
private theorem k925_13 : ClosedSkeleton12 w925_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket925 : List (List Int) := [w925_0,w925_1,w925_2,w925_3,w925_4,w925_5,w925_6,w925_7,w925_8,w925_9,w925_10,w925_11,w925_12,w925_13]
private theorem cov925 : dfaShardWords suffix925 6 = bucket925 := by decide +kernel
theorem close925 (v : List Int) (hv : v ∈ dfaShardWords suffix925 6) : ClosedSkeleton12 v := by
  rw [cov925] at hv
  simp only [bucket925,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k925_0
  · exact hv.symm ▸ k925_1
  · exact hv.symm ▸ k925_2
  · exact hv.symm ▸ k925_3
  · exact hv.symm ▸ k925_4
  · exact hv.symm ▸ k925_5
  · exact hv.symm ▸ k925_6
  · exact hv.symm ▸ k925_7
  · exact hv.symm ▸ k925_8
  · exact hv.symm ▸ k925_9
  · exact hv.symm ▸ k925_10
  · exact hv.symm ▸ k925_11
  · exact hv.symm ▸ k925_12
  · exact hv.symm ▸ k925_13
#print axioms close925
end AK3.Cost13.Batch

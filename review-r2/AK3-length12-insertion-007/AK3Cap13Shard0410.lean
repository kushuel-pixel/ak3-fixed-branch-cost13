import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix410 : List Int := [-6,-6,-1,-1,6,1]
private def w410_0 : List Int := [-1,-1,6,-1,-1,-1,-6,-6,-1,-1,6,1]
private theorem k410_0 : ClosedSkeleton12 w410_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w410_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w410_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w410_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w410_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w410_0 28 (by decide +kernel))
private def w410_1 : List Int := [-1,6,-1,6,-1,-1,-6,-6,-1,-1,6,1]
private theorem k410_1 : ClosedSkeleton12 w410_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w410_2 : List Int := [6,-1,-1,-6,-6,-1,-6,-6,-1,-1,6,1]
private theorem k410_2 : ClosedSkeleton12 w410_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w410_3 : List Int := [-6,-6,-1,-1,6,-1,-6,-6,-1,-1,6,1]
private theorem k410_3 : ClosedSkeleton12 w410_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w410_4 : List Int := [-1,-1,6,1,1,1,-6,-6,-1,-1,6,1]
private theorem k410_4 : ClosedSkeleton12 w410_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w410_5 : List Int := [6,1,-6,-6,1,1,-6,-6,-1,-1,6,1]
private theorem k410_5 : ClosedSkeleton12 w410_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w410_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w410_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w410_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w410_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w410_5 28 (by decide +kernel))
private def w410_6 : List Int := [-1,-6,-6,-1,6,1,-6,-6,-1,-1,6,1]
private theorem k410_6 : ClosedSkeleton12 w410_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w410_7 : List Int := [1,-6,-1,-1,-1,-6,-6,-6,-1,-1,6,1]
private theorem k410_7 : ClosedSkeleton12 w410_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w410_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w410_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w410_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w410_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w410_7 28 (by decide +kernel))
private def w410_8 : List Int := [1,-6,1,1,1,-6,-6,-6,-1,-1,6,1]
private theorem k410_8 : ClosedSkeleton12 w410_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w410_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w410_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w410_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w410_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w410_8 28 (by decide +kernel))
private def w410_9 : List Int := [-6,-6,-6,1,-6,-6,-6,-6,-1,-1,6,1]
private theorem k410_9 : ClosedSkeleton12 w410_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w410_10 : List Int := [6,6,6,1,-6,-6,-6,-6,-1,-1,6,1]
private theorem k410_10 : ClosedSkeleton12 w410_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket410 : List (List Int) := [w410_0,w410_1,w410_2,w410_3,w410_4,w410_5,w410_6,w410_7,w410_8,w410_9,w410_10]
private theorem cov410 : dfaShardWords suffix410 6 = bucket410 := by decide +kernel
theorem close410 (v : List Int) (hv : v ∈ dfaShardWords suffix410 6) : ClosedSkeleton12 v := by
  rw [cov410] at hv
  simp only [bucket410,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k410_0
  · exact hv.symm ▸ k410_1
  · exact hv.symm ▸ k410_2
  · exact hv.symm ▸ k410_3
  · exact hv.symm ▸ k410_4
  · exact hv.symm ▸ k410_5
  · exact hv.symm ▸ k410_6
  · exact hv.symm ▸ k410_7
  · exact hv.symm ▸ k410_8
  · exact hv.symm ▸ k410_9
  · exact hv.symm ▸ k410_10
#print axioms close410
end AK3.Cost13.Batch

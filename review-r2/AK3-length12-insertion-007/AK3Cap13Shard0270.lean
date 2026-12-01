import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix270 : List Int := [-1,-1,-1,-6,1,1]
private def w270_0 : List Int := [6,1,1,-6,-1,-1,-1,-1,-1,-6,1,1]
private theorem k270_0 : ClosedSkeleton12 w270_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w270_1 : List Int := [6,1,1,6,-1,-1,-1,-1,-1,-6,1,1]
private theorem k270_1 : ClosedSkeleton12 w270_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w270_2 : List Int := [1,6,-1,-1,-6,-1,-1,-1,-1,-6,1,1]
private theorem k270_2 : ClosedSkeleton12 w270_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w270_3 : List Int := [-6,1,-6,1,6,-1,-1,-1,-1,-6,1,1]
private theorem k270_3 : ClosedSkeleton12 w270_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w270_4 : List Int := [1,1,-6,-1,-1,-6,-1,-1,-1,-6,1,1]
private theorem k270_4 : ClosedSkeleton12 w270_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w270_5 : List Int := [1,-6,-1,6,-1,6,-1,-1,-1,-6,1,1]
private theorem k270_5 : ClosedSkeleton12 w270_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w270_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w270_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w270_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w270_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w270_5 28 (by decide +kernel))
private def w270_6 : List Int := [1,-6,1,6,-1,6,-1,-1,-1,-6,1,1]
private theorem k270_6 : ClosedSkeleton12 w270_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w270_7 : List Int := [-6,-1,-6,-6,1,6,-1,-1,-1,-6,1,1]
private theorem k270_7 : ClosedSkeleton12 w270_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w270_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w270_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w270_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w270_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w270_7 28 (by decide +kernel))
private def w270_8 : List Int := [-1,6,6,1,6,6,-1,-1,-1,-6,1,1]
private theorem k270_8 : ClosedSkeleton12 w270_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket270 : List (List Int) := [w270_0,w270_1,w270_2,w270_3,w270_4,w270_5,w270_6,w270_7,w270_8]
private theorem cov270 : dfaShardWords suffix270 6 = bucket270 := by decide +kernel
theorem close270 (v : List Int) (hv : v ∈ dfaShardWords suffix270 6) : ClosedSkeleton12 v := by
  rw [cov270] at hv
  simp only [bucket270,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k270_0
  · exact hv.symm ▸ k270_1
  · exact hv.symm ▸ k270_2
  · exact hv.symm ▸ k270_3
  · exact hv.symm ▸ k270_4
  · exact hv.symm ▸ k270_5
  · exact hv.symm ▸ k270_6
  · exact hv.symm ▸ k270_7
  · exact hv.symm ▸ k270_8
#print axioms close270
end AK3.Cost13.Batch

import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix282 : List Int := [-1,-6,1,-6,1,1]
private def w282_0 : List Int := [6,-1,-6,-6,-1,-1,-1,-6,1,-6,1,1]
private theorem k282_0 : ClosedSkeleton12 w282_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w282_1 : List Int := [6,-1,6,6,-1,-1,-1,-6,1,-6,1,1]
private theorem k282_1 : ClosedSkeleton12 w282_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w282_2 : List Int := [1,-6,-6,1,-6,-1,-1,-6,1,-6,1,1]
private theorem k282_2 : ClosedSkeleton12 w282_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w282_3 : List Int := [-6,-1,6,-1,-1,6,-1,-6,1,-6,1,1]
private theorem k282_3 : ClosedSkeleton12 w282_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w282_4 : List Int := [1,-6,-6,-6,-1,6,-1,-6,1,-6,1,1]
private theorem k282_4 : ClosedSkeleton12 w282_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w282_5 : List Int := [1,6,6,6,-1,6,-1,-6,1,-6,1,1]
private theorem k282_5 : ClosedSkeleton12 w282_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w282_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w282_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w282_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w282_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w282_5 28 (by decide +kernel))
private def w282_6 : List Int := [-1,-6,-6,-6,1,6,-1,-6,1,-6,1,1]
private theorem k282_6 : ClosedSkeleton12 w282_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w282_7 : List Int := [6,6,-1,6,1,6,-1,-6,1,-6,1,1]
private theorem k282_7 : ClosedSkeleton12 w282_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w282_8 : List Int := [-1,6,6,6,1,6,-1,-6,1,-6,1,1]
private theorem k282_8 : ClosedSkeleton12 w282_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w282_9 : List Int := [-6,-1,-1,-1,6,6,-1,-6,1,-6,1,1]
private theorem k282_9 : ClosedSkeleton12 w282_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w282_10 : List Int := [-6,1,1,1,6,6,-1,-6,1,-6,1,1]
private theorem k282_10 : ClosedSkeleton12 w282_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w282_11 : List Int := [1,1,-6,1,6,6,-1,-6,1,-6,1,1]
private theorem k282_11 : ClosedSkeleton12 w282_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket282 : List (List Int) := [w282_0,w282_1,w282_2,w282_3,w282_4,w282_5,w282_6,w282_7,w282_8,w282_9,w282_10,w282_11]
private theorem cov282 : dfaShardWords suffix282 6 = bucket282 := by decide +kernel
theorem close282 (v : List Int) (hv : v ∈ dfaShardWords suffix282 6) : ClosedSkeleton12 v := by
  rw [cov282] at hv
  simp only [bucket282,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k282_0
  · exact hv.symm ▸ k282_1
  · exact hv.symm ▸ k282_2
  · exact hv.symm ▸ k282_3
  · exact hv.symm ▸ k282_4
  · exact hv.symm ▸ k282_5
  · exact hv.symm ▸ k282_6
  · exact hv.symm ▸ k282_7
  · exact hv.symm ▸ k282_8
  · exact hv.symm ▸ k282_9
  · exact hv.symm ▸ k282_10
  · exact hv.symm ▸ k282_11
#print axioms close282
end AK3.Cost13.Batch

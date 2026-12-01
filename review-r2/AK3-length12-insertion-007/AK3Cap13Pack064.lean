import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix259 : List Int := [1,-6,-6,1,1,1]
private def w259_0 : List Int := [6,-1,-1,-1,6,1,1,-6,-6,1,1,1]
private theorem k259_0 : ClosedSkeleton12 w259_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w259_1 : List Int := [6,1,1,1,6,1,1,-6,-6,1,1,1]
private theorem k259_1 : ClosedSkeleton12 w259_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w259_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w259_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w259_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w259_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w259_1 28 (by decide +kernel))
private def w259_2 : List Int := [-6,-1,-1,6,-1,-6,1,-6,-6,1,1,1]
private theorem k259_2 : ClosedSkeleton12 w259_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w259_3 : List Int := [-6,-1,-1,6,1,-6,1,-6,-6,1,1,1]
private theorem k259_3 : ClosedSkeleton12 w259_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w259_4 : List Int := [6,1,-6,-1,-6,-6,1,-6,-6,1,1,1]
private theorem k259_4 : ClosedSkeleton12 w259_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w259_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w259_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w259_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w259_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w259_4 28 (by decide +kernel))
private def w259_5 : List Int := [6,6,1,-6,-6,-6,1,-6,-6,1,1,1]
private theorem k259_5 : ClosedSkeleton12 w259_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w259_6 : List Int := [6,-1,-1,-6,-1,6,1,-6,-6,1,1,1]
private theorem k259_6 : ClosedSkeleton12 w259_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w259_7 : List Int := [-6,1,6,-1,6,6,1,-6,-6,1,1,1]
private theorem k259_7 : ClosedSkeleton12 w259_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w259_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w259_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w259_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w259_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w259_7 28 (by decide +kernel))
private def w259_8 : List Int := [-6,1,6,1,6,6,1,-6,-6,1,1,1]
private theorem k259_8 : ClosedSkeleton12 w259_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w259_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w259_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w259_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w259_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w259_8 28 (by decide +kernel))
private def w259_9 : List Int := [6,6,1,6,6,6,1,-6,-6,1,1,1]
private theorem k259_9 : ClosedSkeleton12 w259_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket259 : List (List Int) := [w259_0,w259_1,w259_2,w259_3,w259_4,w259_5,w259_6,w259_7,w259_8,w259_9]
private theorem cov259 : dfaShardWords suffix259 6 = bucket259 := by decide +kernel
theorem close259 (v : List Int) (hv : v ∈ dfaShardWords suffix259 6) : ClosedSkeleton12 v := by
  rw [cov259] at hv
  simp only [bucket259,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k259_0
  · exact hv.symm ▸ k259_1
  · exact hv.symm ▸ k259_2
  · exact hv.symm ▸ k259_3
  · exact hv.symm ▸ k259_4
  · exact hv.symm ▸ k259_5
  · exact hv.symm ▸ k259_6
  · exact hv.symm ▸ k259_7
  · exact hv.symm ▸ k259_8
  · exact hv.symm ▸ k259_9
#print axioms close259
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix260 : List Int := [-6,-6,-6,1,1,1]
private def w260_0 : List Int := [1,-6,-1,6,-1,-1,-6,-6,-6,1,1,1]
private theorem k260_0 : ClosedSkeleton12 w260_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w260_1 : List Int := [1,-6,1,6,-1,-1,-6,-6,-6,1,1,1]
private theorem k260_1 : ClosedSkeleton12 w260_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w260_2 : List Int := [-1,6,6,1,6,-1,-6,-6,-6,1,1,1]
private theorem k260_2 : ClosedSkeleton12 w260_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w260_3 : List Int := [-1,-6,1,6,1,1,-6,-6,-6,1,1,1]
private theorem k260_3 : ClosedSkeleton12 w260_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w260_4 : List Int := [-1,-1,-6,-6,-6,1,-6,-6,-6,1,1,1]
private theorem k260_4 : ClosedSkeleton12 w260_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w260_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w260_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w260_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w260_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w260_4 28 (by decide +kernel))
private def w260_5 : List Int := [1,6,6,-1,6,1,-6,-6,-6,1,1,1]
private theorem k260_5 : ClosedSkeleton12 w260_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w260_6 : List Int := [1,6,6,1,6,1,-6,-6,-6,1,1,1]
private theorem k260_6 : ClosedSkeleton12 w260_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w260_7 : List Int := [-1,-1,6,6,6,1,-6,-6,-6,1,1,1]
private theorem k260_7 : ClosedSkeleton12 w260_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w260_8 : List Int := [-1,6,-1,-1,-1,-6,-6,-6,-6,1,1,1]
private theorem k260_8 : ClosedSkeleton12 w260_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w260_9 : List Int := [-1,6,1,1,1,-6,-6,-6,-6,1,1,1]
private theorem k260_9 : ClosedSkeleton12 w260_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket260 : List (List Int) := [w260_0,w260_1,w260_2,w260_3,w260_4,w260_5,w260_6,w260_7,w260_8,w260_9]
private theorem cov260 : dfaShardWords suffix260 6 = bucket260 := by decide +kernel
theorem close260 (v : List Int) (hv : v ∈ dfaShardWords suffix260 6) : ClosedSkeleton12 v := by
  rw [cov260] at hv
  simp only [bucket260,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k260_0
  · exact hv.symm ▸ k260_1
  · exact hv.symm ▸ k260_2
  · exact hv.symm ▸ k260_3
  · exact hv.symm ▸ k260_4
  · exact hv.symm ▸ k260_5
  · exact hv.symm ▸ k260_6
  · exact hv.symm ▸ k260_7
  · exact hv.symm ▸ k260_8
  · exact hv.symm ▸ k260_9
#print axioms close260
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix261 : List Int := [-1,-1,6,1,1,1]
private def w261_0 : List Int := [-6,-1,-1,-1,-1,-1,-1,-1,6,1,1,1]
private theorem k261_0 : ClosedSkeleton12 w261_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w261_1 : List Int := [-1,-1,-1,-1,-6,-1,-1,-1,6,1,1,1]
private theorem k261_1 : ClosedSkeleton12 w261_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w261_2 : List Int := [-6,1,6,-1,-1,-6,-1,-1,6,1,1,1]
private theorem k261_2 : ClosedSkeleton12 w261_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w261_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w261_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w261_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w261_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w261_2 28 (by decide +kernel))
private def w261_3 : List Int := [6,6,1,6,-1,-6,-1,-1,6,1,1,1]
private theorem k261_3 : ClosedSkeleton12 w261_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w261_4 : List Int := [-6,1,6,1,1,-6,-1,-1,6,1,1,1]
private theorem k261_4 : ClosedSkeleton12 w261_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w261_5 : List Int := [6,6,1,6,1,-6,-1,-1,6,1,1,1]
private theorem k261_5 : ClosedSkeleton12 w261_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w261_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w261_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w261_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w261_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w261_5 28 (by decide +kernel))
private def w261_6 : List Int := [-1,-6,-1,-6,-6,-6,-1,-1,6,1,1,1]
private theorem k261_6 : ClosedSkeleton12 w261_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w261_7 : List Int := [-6,-6,1,-6,-1,6,-1,-1,6,1,1,1]
private theorem k261_7 : ClosedSkeleton12 w261_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w261_8 : List Int := [6,1,-6,1,1,6,-1,-1,6,1,1,1]
private theorem k261_8 : ClosedSkeleton12 w261_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w261_9 : List Int := [-1,-6,-1,6,6,6,-1,-1,6,1,1,1]
private theorem k261_9 : ClosedSkeleton12 w261_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket261 : List (List Int) := [w261_0,w261_1,w261_2,w261_3,w261_4,w261_5,w261_6,w261_7,w261_8,w261_9]
private theorem cov261 : dfaShardWords suffix261 6 = bucket261 := by decide +kernel
theorem close261 (v : List Int) (hv : v ∈ dfaShardWords suffix261 6) : ClosedSkeleton12 v := by
  rw [cov261] at hv
  simp only [bucket261,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k261_0
  · exact hv.symm ▸ k261_1
  · exact hv.symm ▸ k261_2
  · exact hv.symm ▸ k261_3
  · exact hv.symm ▸ k261_4
  · exact hv.symm ▸ k261_5
  · exact hv.symm ▸ k261_6
  · exact hv.symm ▸ k261_7
  · exact hv.symm ▸ k261_8
  · exact hv.symm ▸ k261_9
#print axioms close261
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix262 : List Int := [-6,-1,6,1,1,1]
private def w262_0 : List Int := [-1,-1,-1,-1,-1,-1,-6,-1,6,1,1,1]
private theorem k262_0 : ClosedSkeleton12 w262_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w262_1 : List Int := [-6,1,1,6,-1,-1,-6,-1,6,1,1,1]
private theorem k262_1 : ClosedSkeleton12 w262_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w262_2 : List Int := [6,1,6,-1,-6,-1,-6,-1,6,1,1,1]
private theorem k262_2 : ClosedSkeleton12 w262_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w262_3 : List Int := [1,-6,-1,-1,6,-1,-6,-1,6,1,1,1]
private theorem k262_3 : ClosedSkeleton12 w262_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w262_4 : List Int := [1,-6,1,1,6,-1,-6,-1,6,1,1,1]
private theorem k262_4 : ClosedSkeleton12 w262_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w262_5 : List Int := [1,1,1,1,1,1,-6,-1,6,1,1,1]
private theorem k262_5 : ClosedSkeleton12 w262_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w262_6 : List Int := [6,6,-1,-6,-6,1,-6,-1,6,1,1,1]
private theorem k262_6 : ClosedSkeleton12 w262_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w262_7 : List Int := [1,6,1,-6,-1,-6,-6,-1,6,1,1,1]
private theorem k262_7 : ClosedSkeleton12 w262_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w262_8 : List Int := [6,-1,-6,-6,1,-6,-6,-1,6,1,1,1]
private theorem k262_8 : ClosedSkeleton12 w262_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w262_9 : List Int := [6,-1,6,6,1,-6,-6,-1,6,1,1,1]
private theorem k262_9 : ClosedSkeleton12 w262_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w262_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w262_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w262_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w262_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w262_9 28 (by decide +kernel))
private def w262_10 : List Int := [-1,6,6,1,-6,-6,-6,-1,6,1,1,1]
private theorem k262_10 : ClosedSkeleton12 w262_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w262_11 : List Int := [-6,-6,-6,-6,-6,-6,-6,-1,6,1,1,1]
private theorem k262_11 : ClosedSkeleton12 w262_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket262 : List (List Int) := [w262_0,w262_1,w262_2,w262_3,w262_4,w262_5,w262_6,w262_7,w262_8,w262_9,w262_10,w262_11]
private theorem cov262 : dfaShardWords suffix262 6 = bucket262 := by decide +kernel
theorem close262 (v : List Int) (hv : v ∈ dfaShardWords suffix262 6) : ClosedSkeleton12 v := by
  rw [cov262] at hv
  simp only [bucket262,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k262_0
  · exact hv.symm ▸ k262_1
  · exact hv.symm ▸ k262_2
  · exact hv.symm ▸ k262_3
  · exact hv.symm ▸ k262_4
  · exact hv.symm ▸ k262_5
  · exact hv.symm ▸ k262_6
  · exact hv.symm ▸ k262_7
  · exact hv.symm ▸ k262_8
  · exact hv.symm ▸ k262_9
  · exact hv.symm ▸ k262_10
  · exact hv.symm ▸ k262_11
#print axioms close262
end AK3.Cost13.Batch

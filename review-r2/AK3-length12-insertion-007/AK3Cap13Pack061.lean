import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix247 : List Int := [1,-6,1,1,1,1]
private def w247_0 : List Int := [-1,-1,-6,-6,1,1,1,-6,1,1,1,1]
private theorem k247_0 : ClosedSkeleton12 w247_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w247_1 : List Int := [-6,1,-6,1,-6,1,1,-6,1,1,1,1]
private theorem k247_1 : ClosedSkeleton12 w247_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w247_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_1 28 (by decide +kernel))
private def w247_2 : List Int := [-6,-6,1,-6,-6,1,1,-6,1,1,1,1]
private theorem k247_2 : ClosedSkeleton12 w247_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w247_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w247_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_2 28 (by decide +kernel))
private def w247_3 : List Int := [6,-1,-6,-1,6,1,1,-6,1,1,1,1]
private theorem k247_3 : ClosedSkeleton12 w247_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w247_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w247_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_3 28 (by decide +kernel))
private def w247_4 : List Int := [6,-1,6,-1,6,1,1,-6,1,1,1,1]
private theorem k247_4 : ClosedSkeleton12 w247_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w247_5 : List Int := [-1,-6,-1,-6,-1,-6,1,-6,1,1,1,1]
private theorem k247_5 : ClosedSkeleton12 w247_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w247_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w247_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w247_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w247_5 28 (by decide +kernel))
private def w247_6 : List Int := [-6,1,6,6,-1,-6,1,-6,1,1,1,1]
private theorem k247_6 : ClosedSkeleton12 w247_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w247_7 : List Int := [1,6,1,6,1,-6,1,-6,1,1,1,1]
private theorem k247_7 : ClosedSkeleton12 w247_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w247_8 : List Int := [6,1,6,6,1,-6,1,-6,1,1,1,1]
private theorem k247_8 : ClosedSkeleton12 w247_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w247_9 : List Int := [-1,-6,-6,-1,-6,-6,1,-6,1,1,1,1]
private theorem k247_9 : ClosedSkeleton12 w247_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w247_10 : List Int := [-6,-1,6,6,-1,6,1,-6,1,1,1,1]
private theorem k247_10 : ClosedSkeleton12 w247_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w247_11 : List Int := [1,1,6,1,1,6,1,-6,1,1,1,1]
private theorem k247_11 : ClosedSkeleton12 w247_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w247_12 : List Int := [-1,6,1,-6,1,6,1,-6,1,1,1,1]
private theorem k247_12 : ClosedSkeleton12 w247_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w247_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w247_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w247_12 28 (by decide +kernel))
private def w247_13 : List Int := [-1,6,1,6,1,6,1,-6,1,1,1,1]
private theorem k247_13 : ClosedSkeleton12 w247_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket247 : List (List Int) := [w247_0,w247_1,w247_2,w247_3,w247_4,w247_5,w247_6,w247_7,w247_8,w247_9,w247_10,w247_11,w247_12,w247_13]
private theorem cov247 : dfaShardWords suffix247 6 = bucket247 := by decide +kernel
theorem close247 (v : List Int) (hv : v ∈ dfaShardWords suffix247 6) : ClosedSkeleton12 v := by
  rw [cov247] at hv
  simp only [bucket247,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k247_0
  · exact hv.symm ▸ k247_1
  · exact hv.symm ▸ k247_2
  · exact hv.symm ▸ k247_3
  · exact hv.symm ▸ k247_4
  · exact hv.symm ▸ k247_5
  · exact hv.symm ▸ k247_6
  · exact hv.symm ▸ k247_7
  · exact hv.symm ▸ k247_8
  · exact hv.symm ▸ k247_9
  · exact hv.symm ▸ k247_10
  · exact hv.symm ▸ k247_11
  · exact hv.symm ▸ k247_12
  · exact hv.symm ▸ k247_13
#print axioms close247
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix248 : List Int := [-6,-6,1,1,1,1]
private def w248_0 : List Int := [1,-6,-1,-1,-1,-1,-6,-6,1,1,1,1]
private theorem k248_0 : ClosedSkeleton12 w248_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w248_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w248_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w248_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w248_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w248_0 28 (by decide +kernel))
private def w248_1 : List Int := [-6,-6,-6,1,-6,-1,-6,-6,1,1,1,1]
private theorem k248_1 : ClosedSkeleton12 w248_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w248_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w248_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w248_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w248_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w248_1 28 (by decide +kernel))
private def w248_2 : List Int := [6,6,6,1,-6,-1,-6,-6,1,1,1,1]
private theorem k248_2 : ClosedSkeleton12 w248_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w248_3 : List Int := [1,-6,1,1,1,1,-6,-6,1,1,1,1]
private theorem k248_3 : ClosedSkeleton12 w248_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w248_4 : List Int := [-6,-6,-6,1,-6,1,-6,-6,1,1,1,1]
private theorem k248_4 : ClosedSkeleton12 w248_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w248_5 : List Int := [6,6,6,1,-6,1,-6,-6,1,1,1,1]
private theorem k248_5 : ClosedSkeleton12 w248_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w248_6 : List Int := [-1,-1,-1,-1,-1,-6,-6,-6,1,1,1,1]
private theorem k248_6 : ClosedSkeleton12 w248_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w248_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w248_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w248_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w248_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w248_6 28 (by decide +kernel))
private def w248_7 : List Int := [-6,1,1,6,-1,-6,-6,-6,1,1,1,1]
private theorem k248_7 : ClosedSkeleton12 w248_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w248_8 : List Int := [6,1,6,-1,-6,-6,-6,-6,1,1,1,1]
private theorem k248_8 : ClosedSkeleton12 w248_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket248 : List (List Int) := [w248_0,w248_1,w248_2,w248_3,w248_4,w248_5,w248_6,w248_7,w248_8]
private theorem cov248 : dfaShardWords suffix248 6 = bucket248 := by decide +kernel
theorem close248 (v : List Int) (hv : v ∈ dfaShardWords suffix248 6) : ClosedSkeleton12 v := by
  rw [cov248] at hv
  simp only [bucket248,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k248_0
  · exact hv.symm ▸ k248_1
  · exact hv.symm ▸ k248_2
  · exact hv.symm ▸ k248_3
  · exact hv.symm ▸ k248_4
  · exact hv.symm ▸ k248_5
  · exact hv.symm ▸ k248_6
  · exact hv.symm ▸ k248_7
  · exact hv.symm ▸ k248_8
#print axioms close248
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix249 : List Int := [-1,6,1,1,1,1]
private def w249_0 : List Int := [1,6,6,-1,-1,-1,-1,6,1,1,1,1]
private theorem k249_0 : ClosedSkeleton12 w249_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w249_1 : List Int := [-1,-1,6,6,-1,-1,-1,6,1,1,1,1]
private theorem k249_1 : ClosedSkeleton12 w249_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w249_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w249_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w249_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w249_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w249_1 28 (by decide +kernel))
private def w249_2 : List Int := [-6,-1,6,-1,-6,-1,-1,6,1,1,1,1]
private theorem k249_2 : ClosedSkeleton12 w249_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w249_3 : List Int := [1,-6,-6,-6,-6,-1,-1,6,1,1,1,1]
private theorem k249_3 : ClosedSkeleton12 w249_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w249_4 : List Int := [6,1,6,-1,6,-1,-1,6,1,1,1,1]
private theorem k249_4 : ClosedSkeleton12 w249_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w249_5 : List Int := [-6,-6,-6,-1,-1,-6,-1,6,1,1,1,1]
private theorem k249_5 : ClosedSkeleton12 w249_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w249_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w249_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w249_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w249_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w249_5 28 (by decide +kernel))
private def w249_6 : List Int := [6,6,6,-1,-1,-6,-1,6,1,1,1,1]
private theorem k249_6 : ClosedSkeleton12 w249_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w249_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w249_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w249_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w249_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w249_6 28 (by decide +kernel))
private def w249_7 : List Int := [-6,-1,-6,-6,-1,-6,-1,6,1,1,1,1]
private theorem k249_7 : ClosedSkeleton12 w249_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w249_8 : List Int := [-1,-6,1,6,1,-6,-1,6,1,1,1,1]
private theorem k249_8 : ClosedSkeleton12 w249_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w249_9 : List Int := [-1,-1,-6,-6,-6,-6,-1,6,1,1,1,1]
private theorem k249_9 : ClosedSkeleton12 w249_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w249_10 : List Int := [6,1,-6,-6,-1,6,-1,6,1,1,1,1]
private theorem k249_10 : ClosedSkeleton12 w249_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w249_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w249_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w249_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w249_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w249_10 28 (by decide +kernel))
private def w249_11 : List Int := [-1,6,-1,6,1,6,-1,6,1,1,1,1]
private theorem k249_11 : ClosedSkeleton12 w249_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w249_12 : List Int := [1,1,1,1,6,6,-1,6,1,1,1,1]
private theorem k249_12 : ClosedSkeleton12 w249_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket249 : List (List Int) := [w249_0,w249_1,w249_2,w249_3,w249_4,w249_5,w249_6,w249_7,w249_8,w249_9,w249_10,w249_11,w249_12]
private theorem cov249 : dfaShardWords suffix249 6 = bucket249 := by decide +kernel
theorem close249 (v : List Int) (hv : v ∈ dfaShardWords suffix249 6) : ClosedSkeleton12 v := by
  rw [cov249] at hv
  simp only [bucket249,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k249_0
  · exact hv.symm ▸ k249_1
  · exact hv.symm ▸ k249_2
  · exact hv.symm ▸ k249_3
  · exact hv.symm ▸ k249_4
  · exact hv.symm ▸ k249_5
  · exact hv.symm ▸ k249_6
  · exact hv.symm ▸ k249_7
  · exact hv.symm ▸ k249_8
  · exact hv.symm ▸ k249_9
  · exact hv.symm ▸ k249_10
  · exact hv.symm ▸ k249_11
  · exact hv.symm ▸ k249_12
#print axioms close249
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix250 : List Int := [1,6,1,1,1,1]
private def w250_0 : List Int := [1,6,6,1,1,1,1,6,1,1,1,1]
private theorem k250_0 : ClosedSkeleton12 w250_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w250_1 : List Int := [-1,-1,6,6,1,1,1,6,1,1,1,1]
private theorem k250_1 : ClosedSkeleton12 w250_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w250_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w250_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w250_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_1 28 (by decide +kernel))
private def w250_2 : List Int := [-6,-1,6,-1,-6,1,1,6,1,1,1,1]
private theorem k250_2 : ClosedSkeleton12 w250_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_2 28 (by decide +kernel))
private def w250_3 : List Int := [1,-6,-6,-6,-6,1,1,6,1,1,1,1]
private theorem k250_3 : ClosedSkeleton12 w250_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w250_4 : List Int := [6,1,6,-1,6,1,1,6,1,1,1,1]
private theorem k250_4 : ClosedSkeleton12 w250_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w250_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w250_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w250_4 28 (by decide +kernel))
private def w250_5 : List Int := [-6,-6,-6,-1,-1,-6,1,6,1,1,1,1]
private theorem k250_5 : ClosedSkeleton12 w250_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w250_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w250_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w250_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w250_5 28 (by decide +kernel))
private def w250_6 : List Int := [6,6,6,-1,-1,-6,1,6,1,1,1,1]
private theorem k250_6 : ClosedSkeleton12 w250_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w250_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w250_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w250_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_6 28 (by decide +kernel))
private def w250_7 : List Int := [-6,-1,-6,-6,-1,-6,1,6,1,1,1,1]
private theorem k250_7 : ClosedSkeleton12 w250_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w250_8 : List Int := [-1,-6,1,6,1,-6,1,6,1,1,1,1]
private theorem k250_8 : ClosedSkeleton12 w250_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w250_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w250_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w250_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w250_8 28 (by decide +kernel))
private def w250_9 : List Int := [-1,-1,-6,-6,-6,-6,1,6,1,1,1,1]
private theorem k250_9 : ClosedSkeleton12 w250_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w250_10 : List Int := [6,1,-6,-6,-1,6,1,6,1,1,1,1]
private theorem k250_10 : ClosedSkeleton12 w250_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w250_11 : List Int := [-1,6,-1,6,1,6,1,6,1,1,1,1]
private theorem k250_11 : ClosedSkeleton12 w250_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w250_12 : List Int := [1,1,1,1,6,6,1,6,1,1,1,1]
private theorem k250_12 : ClosedSkeleton12 w250_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket250 : List (List Int) := [w250_0,w250_1,w250_2,w250_3,w250_4,w250_5,w250_6,w250_7,w250_8,w250_9,w250_10,w250_11,w250_12]
private theorem cov250 : dfaShardWords suffix250 6 = bucket250 := by decide +kernel
theorem close250 (v : List Int) (hv : v ∈ dfaShardWords suffix250 6) : ClosedSkeleton12 v := by
  rw [cov250] at hv
  simp only [bucket250,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k250_0
  · exact hv.symm ▸ k250_1
  · exact hv.symm ▸ k250_2
  · exact hv.symm ▸ k250_3
  · exact hv.symm ▸ k250_4
  · exact hv.symm ▸ k250_5
  · exact hv.symm ▸ k250_6
  · exact hv.symm ▸ k250_7
  · exact hv.symm ▸ k250_8
  · exact hv.symm ▸ k250_9
  · exact hv.symm ▸ k250_10
  · exact hv.symm ▸ k250_11
  · exact hv.symm ▸ k250_12
#print axioms close250
end AK3.Cost13.Batch

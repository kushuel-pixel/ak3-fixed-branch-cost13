import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces4_01 : RowPieces :=
  ⟨⟨1976,1979,[1949, 1950, 1951, 1952, 1953, 1954, 1955, 1973, 1974, 1975, 1976],[779, 780, 1977, 1978, 1979]⟩,⟨1991,2020,[1949, 1950, 1951, 1952, 1953, 1954, 1955, 1991],[2011, 2012, 2013, 2014, 779, 780, 2015, 2016, 2017, 192, 193, 2018, 2019, 2020]⟩,1955,[1949, 1950, 1951, 1952, 1953, 1954, 1955],[2021, 2022, 2023, 1990, 2024, 2025, 2026, 1938, 2027]⟩
theorem pieces4_01_0 : testA (routeAt 4 1).left pieces4_01.left = true := by decide +kernel
theorem pieces4_01_1 : testB (routeAt 4 1).left pieces4_01.left = true := by decide +kernel
theorem pieces4_01_2 : testA (routeAt 4 1).right pieces4_01.right = true := by decide +kernel
theorem pieces4_01_3 : testB (routeAt 4 1).right pieces4_01.right = true := by decide +kernel
theorem pieces4_01_4 : testPre (routeAt 4 1) pieces4_01 = true := by decide +kernel
private theorem archived_pair : archivedAt 4 1 = (2024, 2027) := by
  have hr : AK3.FactorLower.Shortlist.roots4[1]? = some (119, 122) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert4,Array.getElem?_append,Array.size_append,sz_oldIds4_0,sz_oldIds4_1,sz_oldIds4_2,sz_oldIds4_3,sz_oldIds4_4,sz_oldIds4_5,sz_oldIds4_6,sz_oldIds4_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 4 1) pieces4_01.left.last pieces4_01.right.last pieces4_01.prefixResult pieces4_01.coreReceipt ==
    some ((2024, 2027),[])) = true := by decide +kernel

theorem pieces4_01_5 : testCoreAt 4 1 pieces4_01 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof4_01 (rev : ReverseAll) : idRow lowIds (routeAt 4 1) = archivedAt 4 1 :=
  all_pieces_sound rev 4 1 pieces4_01 pieces4_01_0 pieces4_01_1 pieces4_01_2 pieces4_01_3 pieces4_01_4 pieces4_01_5
#print axioms proof4_01
end AK3.FactorBridge
